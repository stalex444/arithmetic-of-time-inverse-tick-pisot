module
public import Mathlib
public import InverseTickCount
public import InverseTickEnumeration

@[expose] public section
/-
Solution: proofs of the challenge statements, transferred from the proof
module InverseTickCount (Bohl's triangle parametrization made existential:
a continuous angle function `G` on the modulus interval `[s, r]`, the
intermediate value theorem at the levels `2πj`, distinct levels giving
distinct roots, and `Polynomial.roots` of a degree-`n` polynomial having
exactly `n` elements). The carried modules PdtMorphic and
PdtFamilyBoundaries (from the registered entry PALOMAR-2026-09-01-000012)
supply the family root `r > 1`, the order lemma for `x ↦ xⁿ − x` on
`[1, ∞)`, monicity, root membership, and the measure lower bound and
measure/Pisot equivalence used by (8). Simplicity in the root-count theorem
follows directly from the distinct-root construction and degree exhaustion.
Selmer irreducibility remains the background for identifying polynomial
roots with algebraic conjugates in the ordinary Pisot interpretation.
-/

namespace InverseTickPisot

open Polynomial ComplexConjugate

/-- **(1) The exact root count, for every `n ≥ 2`.** `X^n − X − 1` has
`1 + 2⌊(2n − 1)/6⌋` roots outside the unit circle, `n − 1 − 2⌊(2n − 1)/6⌋`
roots inside, and none on it, in `Polynomial.roots` over `ℂ`; and the roots
are simple, so the counts are counts of distinct roots. (`(2 * n - 1) / 6` is
natural-number division, i.e. the floor.) -/
theorem root_count {n : ℕ} (hn : 2 ≤ n) :
    ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card =
        1 + 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ < 1)).card =
        n - 1 - 2 * ((2 * n - 1) / 6) ∧
      ((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => ‖z‖ = 1)).card = 0 ∧
      (X ^ n - X - 1 : ℂ[X]).roots.Nodup := by
  exact InverseTick.root_count hn

/-- **(2) The forward classification.** `X^n − X − 1` has a root outside the
unit circle with every other root strictly inside (the Pisot condition on
the defining trinomial) iff `n ∈ {2, 3}`. -/
theorem forward_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, z ^ n = z + 1 ∧ 1 < ‖z‖ ∧ ∀ w : ℂ, w ^ n = w + 1 → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 3 := by
  exact InverseTick.forward_pisot_iff hn

/-- **(3) The inverse-tick classification.** The reversal of `X^n − X − 1`
(`Polynomial.reverse`, i.e. `1 − X^(n−1) − X^n`, whose roots are the
inverses of the roots of `X^n − X − 1`) has a root outside the unit circle
with every other root strictly inside iff `n ∈ {2, 4}`. For those `n` the
outside root is negative (`−φ`, `−ψ`), so the reversal is Pisot up to sign. -/
theorem inverse_tick_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot z ∧ 1 < ‖z‖ ∧
      ∀ w : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 4 := by
  exact InverseTick.inverse_tick_pisot_iff hn

/-- **(4) The inverse-tick classification, on the trinomial itself.**
`X^n − X − 1` has a root inside the unit circle with every other root
strictly outside iff `n ∈ {2, 4}`. -/
theorem inside_unique_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ y : ℂ, y ^ n = y + 1 ∧ ‖y‖ < 1 ∧ ∀ x : ℂ, x ^ n = x + 1 → x ≠ y → 1 < ‖x‖) ↔
      n = 2 ∨ n = 4 := by
  exact InverseTick.inside_unique_iff hn

/-- **(5) The degree-4 instance.** For `ψ > 1` with `ψ⁴ = ψ³ + 1`, `−ψ` is a
root of the reversal of `X⁴ − X − 1`, it lies outside the unit circle, and
every other root of the reversal lies strictly inside. The outside root is
negative: `ψ`, not `−ψ`, is the Pisot number. -/
theorem psi_inverse_tick_root {psi : ℝ} (hpsi1 : 1 < psi) (hpsi : psi ^ 4 = psi ^ 3 + 1) :
    (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot (-(psi : ℂ)) ∧ 1 < ‖(-(psi : ℂ))‖ ∧
      ∀ w : ℂ, (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ -(psi : ℂ) → ‖w‖ < 1 := by
  exact InverseTick.psi_inverse_tick_root hpsi1 hpsi

/-- **(6) The golden instance, both ways.** The golden ratio `φ` is a root of
`X² − X − 1` outside the unit circle, and every other root lies strictly
inside; `−φ` is a root of the reversal of `X² − X − 1` outside the unit
circle, and every other root of the reversal lies strictly inside. The
reversal's outside root is negative: Pisot up to sign. -/
theorem golden_both_ways :
    (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 ∧ 1 < ‖(Real.goldenRatio : ℂ)‖ ∧
      (∀ w : ℂ, w ^ 2 = w + 1 → w ≠ (Real.goldenRatio : ℂ) → ‖w‖ < 1) ∧
      (X ^ 2 - X - 1 : ℂ[X]).reverse.IsRoot (-(Real.goldenRatio : ℂ)) ∧
      1 < ‖(-(Real.goldenRatio : ℂ))‖ ∧
      ∀ w : ℂ, (X ^ 2 - X - 1 : ℂ[X]).reverse.IsRoot w →
        w ≠ -(Real.goldenRatio : ℂ) → ‖w‖ < 1 := by
  exact InverseTick.golden_both_ways

/-- **(7) The 2/3 limit.** The proportion of the roots of `X^n − X − 1` that
lie outside the unit circle tends to `2/3` (Stankov, arXiv:1401.1688, Thm 1,
at `a = 1`). -/
theorem outside_proportion_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card : ℝ) / n)
      Filter.atTop (nhds (2 / 3)) := by
  exact InverseTick.outside_proportion_tendsto

/-- **(8) The root lies strictly below the Mahler measure, for every `n ≥ 4`.**
For `q > 1` with `q^n = q + 1`, `q` is strictly less than the Mahler measure of
`X^n − X − 1`. No Siegel hypothesis is used. -/
theorem family_lt_mahlerMeasure {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) :
    q < ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  exact InverseTick.family_lt_mahlerMeasure hn hq1 hq

/-- **(9) Complete root enumeration.** For every `n ≥ 2`, real endpoints and
an indexed family describe all complex roots, with pairwise distinct upper-half-plane
moduli and the exact unit-circle threshold. The construction is existential;
this theorem is not an executable numerical root-isolation algorithm. -/
theorem root_enumeration {n : ℕ} (hn : 2 ≤ n) :
    ∃ s r : ℝ, ∃ w : ℕ → ℂ,
      0 < s ∧ s < 1 ∧ 1 < r ∧ s ^ n + s = 1 ∧ r ^ n = r + 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 →
        w j ^ n = w j + 1 ∧ 0 < (w j).im ∧ s < ‖w j‖ ∧ ‖w j‖ < r ∧
        (1 < ‖w j‖ ↔ j ≤ (2 * n - 1) / 6) ∧
        (‖w j‖ < 1 ↔ (2 * n - 1) / 6 < j)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ (n - 1) / 2 →
        ∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 → ‖w i‖ = ‖w j‖ → i = j) ∧
      (∀ z : ℂ, z ^ n = z + 1 ↔
        z = (r : ℂ) ∨ (Even n ∧ z = -(s : ℂ)) ∨
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ (n - 1) / 2 ∧ (z = w j ∨ z = conj (w j))) := by
  exact InverseTickEnumeration.root_enumeration hn

end InverseTickPisot

/-! ### Axiom audit — every build prints the audit for the compared theorems -/

#print axioms InverseTickPisot.root_count
#print axioms InverseTickPisot.forward_pisot_iff
#print axioms InverseTickPisot.inverse_tick_pisot_iff
#print axioms InverseTickPisot.inside_unique_iff
#print axioms InverseTickPisot.psi_inverse_tick_root
#print axioms InverseTickPisot.golden_both_ways
#print axioms InverseTickPisot.outside_proportion_tendsto
#print axioms InverseTickPisot.family_lt_mahlerMeasure

#print axioms InverseTickPisot.root_enumeration
