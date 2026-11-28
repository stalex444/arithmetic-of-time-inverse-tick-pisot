module
public import Mathlib

@[expose] public section
/-
# The Arithmetic of Time: forward and inverse-tick Pisot members of the family
x^n − x − 1

For every `n ≥ 2` the trinomial `X^n − X − 1` has exactly
`1 + 2⌊(2n − 1)/6⌋` complex roots outside the unit circle, none on it, and
the remaining `n − 1 − 2⌊(2n − 1)/6⌋` inside. This is classical: it is the
case `p = 1`, `a = 1`, `b = c = −1`, `m = 1` of P. Bohl, "Zur Theorie der
trinomischen Gleichungen", Math. Ann. 65 (1908) 556–566, and is printed for
`zⁿ − z^m − 1` as Prop. 3 of P. Drungilas, J. Jankauskas, G. Junevičius,
"On Complex Pisot Numbers That Are Roots of Borwein Trinomials",
Mathematics 12 (2024) 1129; R. Howell, D. Kyle, "Locating trinomial
zeros", Involve 11 (2018) 711–720, Thm 3, applied to the reciprocal
`zⁿ + zⁿ⁻¹ − 1`, is an independent proof. The mathematical results are
classical; the contribution is their uniform formal proof and reusable
root construction. No exhaustive first-formalization claim is made.

"Forward" refers to the trinomial and "inverse-tick" to its reversal
`1 − X^(n−1) − X^n`, whose roots are the inverses of the trinomial's roots.
Corollaries, by floor arithmetic: the trinomial has exactly one root
outside the unit circle (all others strictly inside) iff `n ∈ {2, 3}`
(the forward Pisot members, roots the golden ratio φ and the plastic number
ρ), and exactly one root inside (all others strictly outside), equivalently
its reversal has exactly one root outside, iff `n ∈ {2, 4}` (the
inverse-tick members). For those two `n` the reversal's outside root is
negative, so the reversal is Pisot up to sign: at `n = 4` its outside root
is `−ψ`, where `ψ⁴ = ψ³ + 1` (Siegel's second-smallest Pisot number), and at
`n = 2` it is `−φ`.

"Pisot" is spelled out in the trinomial-roots form: a root outside the unit
circle with every other root of the same polynomial strictly inside. This
form does not require the outside root to be real or positive.

## The compared statements (nine)

The entry compares exactly these nine statements. The count is the main theorem. Statements 2 and 3 are its principal
applications, 4 an equivalent formulation, 5 and 6 concrete instances,
and 7 and 8 further consequences. Statement 9 exposes the complete root
construction as a reusable existential enumeration.

1. `root_count` — the exact count, for every `n ≥ 2`, and simplicity of the roots.
2. `forward_pisot_iff` — forward Pisot iff `n ∈ {2, 3}`.
3. `inverse_tick_pisot_iff` — the reversal has a unique root outside the unit
   circle iff `n ∈ {2, 4}`.
4. `inside_unique_iff` — (3) on the trinomial: one root inside iff `n ∈ {2, 4}`.
5. `psi_inverse_tick_root` — at `n = 4` the reversal's outside root is `−ψ`.
6. `golden_both_ways` — at `n = 2`, `φ` forward and `−φ` for the reversal.
7. `outside_proportion_tendsto` — the proportion of roots outside tends to `2/3`.
8. `family_lt_mahlerMeasure` — for `n ≥ 4` the root `q > 1` lies strictly below
   the Mahler measure of `X^n − X − 1`.
9. `root_enumeration` — all roots, their distinct upper-half-plane moduli,
   and the exact interior/exterior index threshold.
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
  sorry

/-- **(2) The forward classification.** `X^n − X − 1` has a root outside the
unit circle with every other root strictly inside (the Pisot condition on
the defining trinomial) iff `n ∈ {2, 3}`. -/
theorem forward_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, z ^ n = z + 1 ∧ 1 < ‖z‖ ∧ ∀ w : ℂ, w ^ n = w + 1 → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 3 := by
  sorry

/-- **(3) The inverse-tick classification.** The reversal of `X^n − X − 1`
(`Polynomial.reverse`, i.e. `1 − X^(n−1) − X^n`, whose roots are the
inverses of the roots of `X^n − X − 1`) has a root outside the unit circle
with every other root strictly inside iff `n ∈ {2, 4}`. For those `n` the
outside root is negative (`−φ`, `−ψ`), so the reversal is Pisot up to sign. -/
theorem inverse_tick_pisot_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ z : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot z ∧ 1 < ‖z‖ ∧
      ∀ w : ℂ, (X ^ n - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ z → ‖w‖ < 1) ↔
      n = 2 ∨ n = 4 := by
  sorry

/-- **(4) The inverse-tick classification, on the trinomial itself.**
`X^n − X − 1` has a root inside the unit circle with every other root
strictly outside iff `n ∈ {2, 4}`. -/
theorem inside_unique_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ y : ℂ, y ^ n = y + 1 ∧ ‖y‖ < 1 ∧ ∀ x : ℂ, x ^ n = x + 1 → x ≠ y → 1 < ‖x‖) ↔
      n = 2 ∨ n = 4 := by
  sorry

/-- **(5) The degree-4 instance.** For `ψ > 1` with `ψ⁴ = ψ³ + 1`, `−ψ` is a
root of the reversal of `X⁴ − X − 1`, it lies outside the unit circle, and
every other root of the reversal lies strictly inside. The outside root is
negative: `ψ`, not `−ψ`, is the Pisot number. -/
theorem psi_inverse_tick_root {psi : ℝ} (hpsi1 : 1 < psi) (hpsi : psi ^ 4 = psi ^ 3 + 1) :
    (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot (-(psi : ℂ)) ∧ 1 < ‖(-(psi : ℂ))‖ ∧
      ∀ w : ℂ, (X ^ 4 - X - 1 : ℂ[X]).reverse.IsRoot w → w ≠ -(psi : ℂ) → ‖w‖ < 1 := by
  sorry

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
  sorry

/-- **(7) The 2/3 limit.** The proportion of the roots of `X^n − X − 1` that
lie outside the unit circle tends to `2/3` (Stankov, arXiv:1401.1688, Thm 1,
at `a = 1`). -/
theorem outside_proportion_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (((X ^ n - X - 1 : ℂ[X]).roots.filter (fun z => 1 < ‖z‖)).card : ℝ) / n)
      Filter.atTop (nhds (2 / 3)) := by
  sorry

/-- **(8) The root lies strictly below the Mahler measure, for every `n ≥ 4`.**
For `q > 1` with `q^n = q + 1`, `q` is strictly less than the Mahler measure of
`X^n − X − 1`. No Siegel hypothesis is used. -/
theorem family_lt_mahlerMeasure {n : ℕ} (hn : 4 ≤ n) {q : ℝ} (hq1 : 1 < q)
    (hq : q ^ n = q + 1) :
    q < ((X ^ n - X - 1 : ℚ[X]).map (algebraMap ℚ ℂ)).mahlerMeasure := by
  sorry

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
  sorry

end InverseTickPisot
