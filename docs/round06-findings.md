# Round 6: the `γ = 2` exclusion, and a bug in my own scan

Date: 2026-12-08.

## What Gemini caught

I reported to it that in the D14 example "the three guards are not adjacent to
the attacked vertex in `H`, so no legal move exists".  It replied:

> 你把 `H` 和 `G = Ḡ` 的邻接关系反过来。三个守卫在 `H` 中都不与 `1` 相邻，
> 这在补图 `G = Ḡ` 中恰恰意味着三名守卫全部与 `1` 相邻（`{1,ρ,ρ²,ρ⁶}` 在
> `G` 中是一个 `K₄`）。因此三步移动全部合法。

It was right, and I checked:

```
守卫 (1,0)  在 H 中与 1 相邻: False   在 G 中与 1 相邻: True
守卫 (2,0)  在 H 中与 1 相邻: False   在 G 中与 1 相邻: True
守卫 (6,0)  在 H 中与 1 相邻: False   在 G 中与 1 相邻: True
```

The game is played on `G`; a guard may move from `v` to `r` exactly when
`G.adj(v, r)`.  I had tested `H.adj(v, r)`.

**The corrected reading is also more interesting.**  All three moves are legal,
and all three fail: the resulting set no longer dominates `G`.  So the
parallelogram step fails because the closure argument cannot repair the triple,
not because movement is blocked.  That is a stronger statement about the
argument.

### Why the scan results survive

The helper `gamma_inf_at_most(X, k)` was always correct: it reads
`nbr = {v : set(X[v])}` from the graph it is given, and guards move along those
edges.  I verified it against three literature values:

| graph | `γ` | `γ∞` computed | literature |
|---|---|---|---|
| `C₅` | 2 | 3 | 3 |
| `C₄` | 2 | 2 | 2 |
| `P₄` | 2 | 2 | 2 |

So the *function* was fine; the *interpretation* in the D14 write-up was wrong.
I still rewrote the search driver (`search/search_correct.py`) to remove the
naming ambiguity that caused it: the graph under study is now called `X`
throughout, and every quantity (`γ`, `α`, `θ`, `γ∞`) is computed on `X`.

## Gemini's second correction

I had written that the Grötzsch graph is the smallest `K₅`-free graph with
`χ ≥ 5`.  It is not: the 11-vertex Grötzsch graph is triangle-free (`K₃`-free)
with `χ = 4`.  The smallest `K₅`-free graph with `χ ≥ 5` is `C₅ + K₂` on 7
vertices.  Both statements are easy to check and I had conflated them.

## The new theorem: `γ = 2` is impossible

Gemini stated a hard constraint with a six-line proof:

> `γ∞(G) = 2  ⟺  θ(G) = 2`.

If true, no counterexample can have `γ = 2`, because a counterexample needs
`γ = γ∞ < θ`, and `γ∞ = 2` forces `θ = 2`.

I verified the full equivalence exhaustively:

| order | graphs |
|---|---|
| 1 | 1 |
| 2 | 2 |
| 3 | 8 |
| 4 | 64 |
| 5 | 1024 |
| 6 | 32768 |
| 7–9 | 1200 random |

**35,067 graphs, zero violations.**

Formalised in Lean (`GammaThetaGammaTwo.lean`): if the vertices split into two
cliques then some pair dominates.  This is the structural core of
`θ ≤ 2 ⟹ γ ≤ 2`, and it holds for all graphs with no size restriction.

The converse direction (`γ∞ = 2 ⟹ θ = 2`) needs the odd-cycle walk; it is
checked computationally but **not** yet formalised.  That is stated in the file
header.

## The profile of `ω(H)` and `χ(H)` — where Gemini's estimate was wrong

Gemini predicted that among non-abelian Cayley graphs, "`K₄`-free + every pair
has a common neighbour + `χ ≥ 4`" would be "屈指可数" (a handful).  I measured
it.  For graphs `H` with `γ(Ḡ) = 3`:

| group | `γ(Ḡ)=3` | `ω=2` | `ω=3, χ=3` | `ω=3, χ=4` | `ω=4` |
|---|---|---|---|---|---|
| D8 | 16 | 16 | – | – | – |
| D10 | 60 | 60 | – | – | – |
| D12 | 238 | 70 | 96 | **12** | 60 |
| A4 | 88 | – | 68 | **12** | 8 |
| D14 | 672 | 84 | – | **378** | 210 |

**D14 alone has 378 graphs with `ω(H) = 3` and `χ(H) = 4`.**  So the numerical
preconditions `γ = α = 3 < θ = 4` are met abundantly; the binding constraint is
not the colouring profile but `γ∞ = γ` itself.

This is the kind of thing that only a measurement settles.  Gemini's estimate
was off by two orders of magnitude.

## Search status (corrected script)

| group | graphs tested | `γ < θ` | counterexamples |
|---|---|---|---|
| D10 | 229 | 173 | 0 |
| D12 | 880 | 623 | 0 |
| A4 | 220 | 205 | 0 |
| D14 | in progress | | 0 so far |

D10 is order 10, inside Virgile's exhaustive range `n ≤ 11`, so zero is
expected there.  D12 and D14 are outside it.

## What this adds up to

Three independent obstructions now:

1. **Abelian Cayley** → forces `SRG(v,k,1,2)`, and below 243 only Conway's 99
   survives, which has no abelian Cayley realisation.  (Rounds 4–5.)
2. **`γ = 3` + `λ ≤ 1`** → the parallelogram step needs commutativity; D14 is a
   concrete witness that it fails without it.  (Round 5.)
3. **`γ = 2`** → impossible, for any graph, by the `γ∞ = 2 ⟺ θ = 2` theorem.
   (Round 6.)

None of these is a counterexample.  All of them shrink where one can live.
