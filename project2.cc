/*
 * Copyright (C) Mohsen Zohrevandi, 2017
 *               Rida Bazzi 2019
 * Do not share this file with anyone
 */
#include <iostream>
#include <cstdio>
#include <cstdlib>
#include "lexer.h"
#include <set>
#include <algorithm>
#include <unordered_map>
#include <map>

using namespace std;

LexicalAnalyzer lexer;
struct rule {
    string lhs;
    vector<string> rhs;
    // Overload to assist in sorting the rules
    bool operator<(const rule& second) const {
        if (lhs < second.lhs) {
            return true;
        }
        if (second.lhs < lhs) {
            return false;
        }
        return rhs < second.rhs;
    }
};
vector<rule> grammar;
set<string> nonTerminals;
vector<string> NT;
vector<string> T;
vector<string> universe;
set<string> nullable;
unordered_map<string, set<string>> first;
unordered_map<string, set<string>> follow;
vector<rule> G1;
vector<string> NT1;
string ntName;
int ntCount;

void syntax_error()
{
    cout << "SYNTAX ERROR !!!!!!!!!!!!!!\n";
    exit(1);
}

Token expect(TokenType expected_type)
{
    Token t = lexer.GetToken();
    if (t.token_type != expected_type)
        syntax_error();
    return t;
}

vector<string> parseIdList() {
    vector<string> idList;
    while (lexer.peek(1).token_type == ID) {
        Token t = expect(ID);
        idList.push_back(t.lexeme);
    }
    return idList;
}

vector<vector<string>> parseRHS() {
    vector<vector<string>> rhs;
    rhs.push_back(parseIdList());
    while (lexer.peek(1).token_type == OR) {
        expect(OR);
        rhs.push_back(parseIdList());
    }
    return rhs;
}

void parseRule() {
    Token lhs = expect(ID);
    expect(ARROW);
    vector<vector<string>> rhs = parseRHS();
    expect(STAR);
    for (auto r: rhs) {
        rule newRule;
        newRule.lhs = lhs.lexeme;
        newRule.rhs = r;
        grammar.push_back(newRule);
    }
}

void parseRuleList() {
    while (lexer.peek(1).token_type == ID) {
        parseRule();
    }
}

bool isNonTerminal(string symbol) {
    if (nonTerminals.find(symbol) != nonTerminals.end()) {
        return true;
    }
    return false;
}

// read grammar
void ReadGrammar() {
    parseRuleList();
    expect(HASH);
    // Add EOF symbol to the universe
    universe.push_back("$");
    // Get nonterminals
    for (auto r: grammar) {
        nonTerminals.insert(r.lhs);
    }
    for (auto r: grammar) {
        // Read nonterminals at the left hand side into nonterminal vector and universe
        if (std::find(NT.begin(), NT.end(), r.lhs) == NT.end()) {
            NT.push_back(r.lhs);
            universe.push_back(r.lhs);
        }
        for (auto s: r.rhs) {
            // Read nonterminals at the right hand side into nonterminal vector and universe in appearing order
            if (isNonTerminal(s) && std::find(NT.begin(), NT.end(), s) == NT.end()) {
                NT.push_back(s);
                universe.push_back(s);
            }
            // Read terminals into terminal vector and universe in appearing order
            else if (!isNonTerminal(s) && std::find(T.begin(), T.end(), s) == T.end()) {
                T.push_back(s);
                universe.push_back(s);
            }
        }
    }
}

void getNullable() {
    // Check if rules have empty right hand sides
    for (auto r: grammar) {
        if (r.rhs.empty()) {
            nullable.insert(r.lhs);
        }
    }
    // Track if the nullable set has changed
    bool change = true;
    while (change == true) {
        change = false;
        for (auto r: grammar) {
            // Check if the whole right hand side is nullable
            bool isNullable = true;
            for (auto s: r.rhs) {
                if (nullable.find(s) == nullable.end()) {
                    isNullable = false;
                    break;
                }
            }
            // If the entire right hand side is nullable, so is the left hand side
            if (isNullable) {
                if (nullable.insert(r.lhs).second) {
                    change = true;
                }
            }
        }
    }
}

void getFirst() {
    // Find nullable nonterminals and initialize FIRST sets
    getNullable();
    for (auto nt: NT) {
        first.insert({nt, {}});
    }
    for (auto t: T) {
        first.insert({t, {t}});
    }
    // Track if the FIRST sets have changed
    bool change = true;
    while (change == true) {
        change = false;
        for (auto r: grammar) {
            if (!r.rhs.empty()) {
                // If A -> Ba, add FIRST(B) to FIRST(A)
                size_t oldSize = first[r.lhs].size();
                first[r.lhs].insert(first[r.rhs[0]].begin(), first[r.rhs[0]].end());
                if (first[r.lhs].size() > oldSize) {
                    change = true;
                }
                // If A -> B0B1B2... and B0...Bn are nullable, add FIRST(Bn+1) to FIRST(A)
                if (r.rhs.size() >= 2) {
                    for (int i = 0; i < r.rhs.size() - 1; i++) {
                        if (nullable.find(r.rhs[i]) != nullable.end()) {
                            size_t oldSize = first[r.lhs].size();
                            first[r.lhs].insert(first[r.rhs[i + 1]].begin(), first[r.rhs[i + 1]].end());
                            if (first[r.lhs].size() > oldSize) {
                                change = true;
                            }
                        }
                        else {
                            break;
                        }
                    }
                }
            }
        }
    }
}

void getFollow() {
    // Get FIRST sets and initialize FOLLOW sets
    getFirst();
    for (auto nt: NT) {
        follow.insert({nt, {}});
    }
    follow[NT[0]].insert("$");
    // Track if the FOLLOW sets have changed
    bool change = true;
    while (change == true) {
        change = false;
        for (auto r: grammar) {
            for (int i = 0; i < r.rhs.size(); i++) {
                if (isNonTerminal(r.rhs[i])) {
                    // If B -> aAC0..., add FIRST(C0) to FOLLOW(A); if C0...Ci is nullable, add FIRST(Ci+1) to FOLLOW(A)
                    bool isNullable = true;
                    for (int j = i + 1; j < r.rhs.size(); j++) {
                        size_t oldSize = follow[r.rhs[i]].size();
                        follow[r.rhs[i]].insert(first[r.rhs[j]].begin(), first[r.rhs[j]].end());
                        if (follow[r.rhs[i]].size() > oldSize) {
                            change = true;
                        }
                        if (nullable.find(r.rhs[j]) == nullable.end()) {
                            isNullable = false;
                            break;
                        }
                    }
                    // If B -> aA, add FOLLOW(B) to FOLLOW(A); if B -> aAC0... and C0...Ck is nullable, add FOLLOW(B) to FOLLOW(A)
                    if (i + 1 == r.rhs.size() || isNullable) {
                        size_t oldSize = follow[r.rhs[i]].size();
                        follow[r.rhs[i]].insert(follow[r.lhs].begin(), follow[r.lhs].end());
                        if (follow[r.rhs[i]].size() > oldSize) {
                            change = true;
                        }
                    }
                }
            }
        }
    }
}

// Replace a nonterminal with its definitions and append the suffix to each new rule
vector<vector<string>> replace(const vector<vector<string>> &ntRules, const vector<string> &suffix) {
    vector<vector<string>> result;
    for (auto &rhs : ntRules) {
        vector<string> new_rhs = rhs;
        new_rhs.insert(new_rhs.end(), suffix.begin(), suffix.end());
        result.push_back(new_rhs);
    }
    return result;
}

// Eliminate immediate left recursion
vector<rule> immediateLeft(const string &nt, const vector<vector<string>> &RHS) {
    // Initialize the left recursive and non-left recursive rules
    vector<vector<string>> isLR;
    vector<vector<string>> notLR;
    for (auto &rhs : RHS) {
        // Get the suffixes of the left recursive rules, or the entire non-left recursive rules
        if (!rhs.empty() && rhs[0] == nt) {
            vector<string> suffix(rhs.begin() + 1, rhs.end());
            isLR.push_back(suffix);
        } 
        else {
            notLR.push_back(rhs);
        }
    }
    // If there are no left recursive rules, return the original rules
    vector<rule> result;
    if (isLR.empty()) {
        for (auto &rhs : notLR) {
            result.push_back({nt, rhs});
        }
        return result;
    }
    // Create a new nonterminal
    ntCount++;
    string nt1 = nt + to_string(ntCount);
    // Create the new rules leading to the new nonterminal
    for (auto &rhs : notLR) {
        vector<string> new_rhs = rhs;
        new_rhs.push_back(nt1);
        result.push_back({nt, new_rhs});
    }
    // Create the new nonterminal's rules, including epsilon
    for (auto &rhs : isLR) {
        vector<string> new_rhs = rhs;
        new_rhs.push_back(nt1);
        result.push_back({nt1, new_rhs});
    }
    result.push_back({nt1, {""}});
    return result;
}

// Eliminate both immediate and indirect left recursion
vector<rule> leftRecursion() {
    // Store the grammar in a map for easier indexing
    map<string, vector<vector<string>>> gMap;
    for (auto &r : grammar) {
        gMap[r.lhs].push_back(r.rhs);
    }
    // Initialize the new list of nonterminals
    for (auto &p : gMap) {
        NT1.push_back(p.first);
    }
    for (int i = 0; i < NT1.size(); i++) {
        // Initialize ntCount for naming new nonterminals
        ntCount = 0;
        string nt1 = NT1[i];
        for (int j = 0; j < i; j++) {
            string nt2 = NT1[j];
            vector<vector<string>> ntRules;
            for (auto &rhs : gMap[nt1]) {
                // Check if the rule has the form Ai -> Aj y and replace it
                if (!rhs.empty() && rhs[0] == nt2) {
                    vector<string> suffix(rhs.begin() + 1, rhs.end());
                    vector<vector<string>> replacement = replace(gMap[nt2], suffix);
                    for (auto &r : replacement) {
                        ntRules.push_back(r);
                    }
                } 
                // Otherwise, leave it be for now
                else {
                    ntRules.push_back(rhs);
                }
            }
            // Update i's rules
            gMap[nt1] = ntRules;
        }
        // Eliminate immediate left recursion for the nonterminal
        vector<rule> immediate = immediateLeft(nt1, gMap[nt1]);
        gMap[nt1].clear();
        for (auto &r : immediate) {
            gMap[r.lhs].push_back(r.rhs);
        }
    }
    // Convert the grammar map back into a vector and return it
    vector<rule> result;
    for (auto &rules : gMap) {
        for (auto &rhs : rules.second) {
            result.push_back({rules.first, rhs});
        }
    }
    return result;
}

/* 
 * Task 1: 
 * Printing the terminals, then nonterminals of grammar in appearing order
 * output is one line, and all names are space delineated
*/
void Task1()
{
    for (auto t: T) {
        cout << t << " ";
    }
    for (auto nt: NT) {
        cout << nt << " ";
    }
}

/*
 * Task 2:
 * Print out nullable set of the grammar in specified format.
*/
void Task2()
{
    getNullable();
    string sep = "";
    cout << "Nullable = { ";
    for (auto nt: NT) {
        if (nullable.find(nt) != nullable.end()) {
            cout << sep << nt;
            sep = " , ";
        }
    }
    cout << " }";
}

// Task 3: FIRST sets
void Task3()
{
    getFirst();
    for (auto nt: NT) {
        cout << "FIRST(" << nt << ") = { ";
        string sep = "";
        for (auto s: universe) {
            if (first[nt].find(s) != first[nt].end()) {
                cout << sep << s;
                sep = " , ";
            }
        }
        cout << " }\n";
    }
}

// Task 4: FOLLOW sets
void Task4()
{
    getFollow();
    for (auto nt: NT) {
        cout << "FOLLOW(" << nt << ") = { ";
        string sep = "";
        for (auto s: universe) {
            if (follow[nt].find(s) != follow[nt].end()) {
                cout << sep << s;
                sep = " , ";
            }
        }
        cout << " }\n";
    }
}

// Task 5: left factoring
void Task5()
{
    // Sort the new grammar lexicographically before outputting
    std::sort(G1.begin(), G1.end());
    for (auto r: G1) {
        cout << r.lhs << " -> ";
        for (auto s: r.rhs) {
            cout << s << " ";
        }
        cout << "#\n";
    }
}

// Task 6: eliminate left recursion
void Task6()
{
    G1 = leftRecursion();
    // Sort the new grammar lexicographically before outputting
    std::sort(G1.begin(), G1.end());
    for (auto r: G1) {
        cout << r.lhs << " -> ";
        for (auto s: r.rhs) {
            cout << s << " ";
        }
        cout << "#\n";
     }
}
    
int main (int argc, char* argv[])
{
    int task;

    if (argc < 2)
    {
        cout << "Error: missing argument\n";
        return 1;
    }

    /*
       Note that by convention argv[0] is the name of your executable,
       and the first argument to your program is stored in argv[1]
     */

    task = atoi(argv[1]);
    
    ReadGrammar();  // Reads the input grammar from standard input
                    // and represent it internally in data structures
                    // ad described in project 2 presentation file

    switch (task) {
        case 1: Task1();
            break;

        case 2: Task2();
            break;

        case 3: Task3();
            break;

        case 4: Task4();
            break;

        case 5: Task5();
            break;
        
        case 6: Task6();
            break;

        default:
            cout << "Error: unrecognized task number " << task << "\n";
            break;
    }
    return 0;
}

