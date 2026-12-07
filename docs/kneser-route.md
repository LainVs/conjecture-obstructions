# Non-Cayley candidates: the Kneser route fails

Date: 2026-12-08.

## Why I looked here

The paper's open question is "find smaller graphs with `γ = γ∞ < θ`".  It does
**not** restrict to Cayley graphs or strongly regular graphs.  Round 6 pointed
at Kneser graphs and their complements, which the paper itself cites as a
source of high-chromatic graphs.  Kneser graphs are vertex-transitive but
usually **not** Cayley, so they fall outside the rigidity theorem entirely.

## The window

For `H = K(n,3)` (vertices = 3-subsets of `[n]`, edges = disjointness), and
`G = Ḣ`:

| quantity | value | reason |
|---|---|---|
| `α(G) = ω(H)` | `⌊n/3⌋` | a clique in `H` is a set of pairwise disjoint triples |
| `θ(G) = χ(H)` | `n − 4` | Lovász: `χ(K(n,r)) = n − 2r + 2` |
| `γ(G) = 3` requires | `n ≥ 9` | any two triples need a common disjoint triple; worst case `|A ∪ B| = 6` |

So `n = 9` is the smallest case with `γ = α = 3 < 5 = θ`.  The static
preconditions hold exactly.  `n = 10, 11` give `θ = 6, 7` with the same
`γ = α = 3`.

## What happened

I computed `γ∞` exactly (fixpoint over all dominating triples, guards moving
along `G`-edges):

| graph | vertices | `γ` | `α` | `θ` | dominating triples | eternal survivors | result |
|---|---|---|---|---|---|---|---|
| `K(9,3)` complement | 84 | 3 | 3 | 5 | 41,860 | **0** (died round 2) | not a counterexample |
| `K(10,3)` complement | 120 | 3 | 3 | 6 | 40,600 | **0** (died round 1) | not a counterexample |
| `K(11,3)` complement | 165 | 3 | 3 | 7 | 15,400 | **0** (died round 1) | not a counterexample |

All three satisfy `γ = α < θ` and all three fail `γ∞ = γ`.

## The mechanism, concretely

For `K(9,3)` complement, take the dominating triple

```
D = { {0,1,2}, {0,1,3}, {4,5,6} }.
```

Attack the triple `{0,1,4}`.  Then:

- the guards on `{0,1,2}` and `{0,1,3}` are both adjacent (in `G`) to `{0,1,4}`,
  since they share `{0,1}`;
- but after moving either of them to `{0,1,4}`, the set `{ {0,1,4}, {0,1,3}, {4,5,6} }`
  (say) leaves some triple uncovered, because the remaining guard `{0,1,3}` and
  the new `{0,1,4}` are "too close" - they share `{0,1}` and leave the same
  vertices uncovered.

So domination-by-three fails not on the first attack for `K(9,3)` (345 triples
survive round 1) but on the second.  For `K(10,3)` and `K(11,3)` it fails
immediately: no dominating triple can answer even one attack while staying
dominating.

The pattern is that in `K(n,3)` complement, dominating triples are plentiful but
locally fragile: they dominate by spreading out, and any single-guard move
concentrates the configuration on a shared pair, which immediately loses
coverage.  High chromatic number comes from the *same* spreading that makes the
dominating triples brittle.

## What this rules out, and what it does not

Ruled out: `K(n,3)` complement for `n = 9, 10, 11`, which are the only sizes
where `γ = 3` and `θ > 3` simultaneously.  These are the natural
high-symmetry, high-chromatic non-Cayley candidates.

Not ruled out: other non-Cayley vertex-transitive graphs, e.g. other
association schemes, generalized polygons, or graphs with `γ ≥ 4`.  But for
`γ ≥ 4` the static condition `θ > γ` needs `χ ≥ 5` on a `K₅`-free graph, and
the same fragility argument plausibly applies.

## Honest status

This is a negative result on one family, not on the question.  The smallest
counterexample is still the published 243-vertex graph.  What the Kneser
computations add is a second independent instance of the same lesson already
visible from `C₅ ⊔ C₅` and the D14 search: satisfying `γ = α < θ` is easy;
the eternal condition `γ∞ = γ` is what bites, and it bites hardest exactly
where the graph is highly symmetric.

## Reproduction

`search/k93_theory.py` (`K(9,3)`, uses Lovász for `θ`),
`search/kneser_n10_11.py` (`K(10,3)`, `K(11,3)`).
Both compute `γ∞` by the fixpoint over dominating triples with guards moving
along the graph under study.
