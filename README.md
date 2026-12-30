# The largest error in Written on the Wall II, Problem 281

For a connected finite simple graph of order n ≥ 3, let f count the vertices at which the open neighborhood in the complement has the smallest independence number, measured in the complement. The maximum of total domination number minus matching number minus f is exactly max(0, floor((n−10)/3)). Thus a counterexample exists at every order from thirteen onwards, and at no smaller admissible order.

The [mathematical proof](Theorem.md) includes the prior examples, the sharp upper bound and witnesses at every order. See the [standalone specification](Challenge.lean) and [solution](Solution.lean).

| Theorem in MaxInd.WOW281 | Content |
|---|---|
| wellDefined | The four graph parameters exist and are unique |
| maximumError | The signed bound is attained and holds for all graphs of the given order |
| violationOrders | A graph violating the conjecture exists exactly when n ≥ 13 |

## Reproduction

Use Lean 4.37.1 with the bundled Lake and Std. Run "lake build Solution" and "lake build Challenge". The three specification holes occur only in Challenge. Solution does not import Challenge. The [comparator configuration](comparator.json) fixes the target names and permitted axioms.

Some elementary finite-set and reachability definitions and lemmas in [Basic](Basic.lean) and the corresponding declarations in Challenge reuse code from [Independent domination after deleting maximum-degree vertices](https://github.com/Ranbaixin/independent-domination-extremal/tree/dfbc8ee169ab9a63dde2703e1d07599f165ab631). The following notice applies to that code.

MIT License

Copyright (c) 2026 Ran Baixin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

## Disclosure

OpenAI Codex (GPT-6) and its native subagents developed the mathematical proofs, wrote the exposition and Lean code, searched related work and checked the arguments. The Lean default kernel and con-ron accepted the local proof export. Both con-ron and Lake's comparison procedure matched the three declarations. No human peer review or priority claim is implied.
