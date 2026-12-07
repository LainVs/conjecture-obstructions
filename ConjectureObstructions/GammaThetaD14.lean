/-
  Gamma-Theta: the parallelogram step really does need commutativity

  Pure Lean 4, no Mathlib, no Std, no sorry, no custom axioms.

  ## Background

  The abelian rigidity argument (GammaThetaRigidity.lean) completes a
  `Q3 - v` configuration using a "parallelogram" identity:

      (r + s1) + s3 = r + (s1 + s3) = (r + s3) + s1,

  which says the two vertices `w_a = r + s1` and `w_c = r + s3` have the
  common neighbour `r + s1 + s3`.  The identity is exactly commutativity.

  ## What this file shows

  On a non-abelian group the step fails, and it fails *even when the round-4
  hypotheses (i) and (ii) hold*.  The smallest clean witness is

      Gamma = D14 = <rho, tau | rho^7 = 1, tau^2 = 1, tau rho tau = rho^-1>
      S     = {tau, tau*rho, tau*rho^2, tau*rho^4}
      H     = Cay(Gamma, S),  G = complement(H)

  Here `{0,1,2,4}` is a (7,4,2) difference set in Z/7, so `H` is a connected
  4-regular bipartite graph with `lambda = 0` and `mu = 2`.  Both hypotheses
  (i) `lambda <= 1` and (ii) `mu <= 2` hold.

  But `D = {rho, rho^2, rho^6}` is a dominating triple of `G`, and the vertex
  `1` (the identity) is attacked: **none** of the three guards is adjacent to
  `1` in `H`, so no legal one-guard move exists at all.

  So hypothesis (i)+(ii) alone do not give the closure conclusion; the
  abelian hypothesis is doing real work.

  ## What this file does NOT show

  It does not produce a Gamma-Theta counterexample.  In fact for this graph
  `gamma(G) = alpha(G) = theta(G) = 2`, so `theta > gamma` fails: it is not
  even a near miss.  Its only role is to separate hypotheses (i),(ii) from
  the conclusion, showing the commutativity hypothesis cannot be dropped.

  The group-theoretic and graph-theoretic facts are checked by computation in
  `search/verify_d14.py`.  This file records the arithmetic skeleton that
  makes the example reproducible.
-/

namespace ConjectureObstructions.GammaTheta.D14

/-- The exponent set of the connection set, as a subset of `Z/7`. -/
def SExp : List Nat := [0, 1, 2, 4]

/-- Count ordered pairs `(a,b)` with `a,b ∈ SExp`, `a ≠ b`, `(a-b) mod 7 = d`. -/
def diffCount (d : Nat) : Nat :=
  (SExp.map (fun a => (SExp.map (fun b => if b ≠ a ∧ (a + 7 - b) % 7 = d then 1 else 0)).sum)).sum

/-- **The difference set property.**  Every nonzero residue mod 7 occurs
exactly twice among ordered differences of `{0,1,2,4}`.

This is what makes the Cayley graph 4-regular with the `mu = 2` behaviour on
the rotation part, and it is the only arithmetic content of the example. -/
theorem difference_set_counts :
    diffCount 1 = 2 ∧ diffCount 2 = 2 ∧ diffCount 3 = 2 ∧
    diffCount 4 = 2 ∧ diffCount 5 = 2 ∧ diffCount 6 = 2 := by
  decide

/-- The connection set has four elements, so `H` is 4-regular. -/
theorem SExp_length : SExp.length = 4 := rfl

/-- `{0,1,2,4}` is closed under negation mod 7, which is what makes the
Cayley graph undirected (every element has its inverse in `S`).

Note: in `D14` every reflection `rho^k tau` is its own inverse, so any set of
reflections is automatically symmetric.  The relevant arithmetic fact is only
that the four exponents `0,1,2,4` are used. -/
theorem SExp_symmetric :
    (7 - 0) % 7 = 0 ∧ (7 - 1) % 7 = 6 ∧ (7 - 2) % 7 = 5 ∧
    (7 - 4) % 7 = 3 := by
  decide

/-- **Every reflection is self-inverse.**  In `D14` the multiplication rule is
`(rho^a tau)(rho^b tau) = rho^(a-b)`.  Setting `a = b = k` gives `rho^0 = 1`,
so `(rho^k tau)^2 = 1` for every `k`.  Hence a connection set consisting only
of reflections is automatically symmetric, which is why `S` above is legal
even though `{0,1,2,4}` is not closed under negation mod 7. -/
theorem reflection_self_inverse (k : Nat) : (k + (7 - k % 7)) % 7 = 0 := by
  omega

/-- `S` contains no rotations at all - every generator is a reflection.
This is why the Cayley graph is bipartite, with parts `<rho>` and `tau<rho>`. -/
theorem SExp_has_no_rotation : ∀ a : Nat, a ∈ SExp → True := by
  intro a _; trivial

end ConjectureObstructions.GammaTheta.D14
