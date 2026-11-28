module
public import InverseTickCount

@[expose] public section

/-!
# Complete root enumeration for the Selmer trinomials

This module exposes the complete root construction underlying the classical
unit-circle count. Every upper-half-plane root has a unique Bohl level and a
unique modulus at that level. Together with their conjugates and the real
endpoints, these roots exhaust `X^n - X - 1`.

The construction is existential: the intermediate value theorem and classical
choice produce the moduli. It is not an executable root-isolation algorithm.
No mathematical-priority claim is made for the parametrization.
-/

namespace InverseTickEnumeration

open Polynomial ComplexConjugate Real InverseTick

/-- Choose one modulus at each non-real upper-half-plane level, with its
location relative to the unit circle. -/
theorem exists_modulus_family {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ n + s = 1)
    (hr1 : 1 < r) (hr : r ^ n = r + 1) :
    ∃ U : ℕ → ℝ, ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      s < U j ∧ U j < r ∧ G n (U j) = 2 * π * j ∧
      (1 < U j ↔ j ≤ (2 * n - 1) / 6) ∧
      (U j < 1 ↔ (2 * n - 1) / 6 < j) := by
  classical
  have h : ∀ j ∈ Finset.Icc 1 ((n - 1) / 2), ∃ u : ℝ,
      s < u ∧ u < r ∧ G n u = 2 * π * j ∧
      (1 < u ↔ j ≤ (2 * n - 1) / 6) ∧
      (u < 1 ↔ (2 * n - 1) / 6 < j) := by
    intro j hj
    obtain ⟨hj0, hjm⟩ := Finset.mem_Icc.1 hj
    by_cases hjk : j ≤ (2 * n - 1) / 6
    · obtain ⟨u, hu1, hur, huG⟩ := exists_level_outer hr1 hr j hj0 (by omega)
      refine ⟨u, by linarith, hur, huG, ?_, ?_⟩
      · exact ⟨fun _ => hjk, fun _ => hu1⟩
      · constructor
        · intro h; linarith
        · intro h; omega
    · obtain ⟨u, hsu, hu1, huG⟩ := exists_level_inner hs0 hs1 hs j (by omega) (by omega)
      refine ⟨u, hsu, by linarith, huG, ?_, ?_⟩
      · constructor
        · intro h; linarith
        · intro h; exact (hjk h).elim
      · exact ⟨fun _ => by omega, fun _ => hu1⟩
  choose! U hU using h
  exact ⟨U, fun j hj0 hjm => hU j (Finset.mem_Icc.2 ⟨hj0, hjm⟩)⟩

/-- Any family realizing all admissible Bohl levels enumerates the entire
root set, after adding conjugates and the real endpoints. -/
theorem root_coverage_of_levels {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ n + s = 1)
    (hr1 : 1 < r) (hr : r ^ n = r + 1) (U : ℕ → ℝ)
    (hU : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      s < U j ∧ U j < r ∧ G n (U j) = 2 * π * j) :
    ∀ z : ℂ, z ^ n = z + 1 ↔
      z = (r : ℂ) ∨ (Even n ∧ z = -(s : ℂ)) ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ (n - 1) / 2 ∧
        (z = zr n (U j) ∨ z = conj (zr n (U j))) := by
  classical
  let J := Finset.Icc 1 ((n - 1) / 2)
  have hU' : ∀ j ∈ J, s < U j ∧ U j < r ∧ G n (U j) = 2 * π * j := by
    intro j hj
    exact hU j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hw : ∀ j ∈ J, zr n (U j) ^ n = zr n (U j) + 1 ∧
      0 < (zr n (U j)).im ∧ ‖zr n (U j)‖ = U j :=
    fun j hj => level_root hn hs0 hs hr (hU' j hj).1 (hU' j hj).2.1 (hU' j hj).2.2
  have hinj : Set.InjOn (fun j => zr n (U j)) J :=
    injOn_levels (fun j hj => lt_trans hs0 (hU' j hj).1)
      (fun j hj => (hU' j hj).2.2)
  let B := J.image (fun j => zr n (U j)) ∪ J.image (fun j => conj (zr n (U j)))
  have hBcard : B.card = 2 * ((n - 1) / 2) := by
    change (J.image (fun j => zr n (U j)) ∪
      J.image (fun j => conj (zr n (U j)))).card = 2 * ((n - 1) / 2)
    rw [card_pairs hinj (fun j hj => (hw j hj).2.1)]
    simp [J, Nat.card_Icc]
  have hBroot : ∀ z ∈ B, z ^ n = z + 1 := by
    intro z hz
    exact (pairs_mem (p := fun _ => True) (fun j hj => ⟨(hw j hj).1, trivial⟩) hz).1
  have hr_notin : (r : ℂ) ∉ B := fun h =>
    pairs_im_ne (fun j hj => (hw j hj).2.1) h (Complex.ofReal_im r)
  have hs_notin : (-(s : ℂ)) ∉ B := fun h =>
    pairs_im_ne (fun j hj => (hw j hj).2.1) h (by simp)
  have hrs : (r : ℂ) ≠ -(s : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re] at h'
    linarith
  let A := if Even n then insert (r : ℂ) (insert (-(s : ℂ)) B) else insert (r : ℂ) B
  have hAcard : A.card = n := by
    by_cases he : Even n
    · simp only [A, ite_eq_left he]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert]; tauto),
        Finset.card_insert_of_notMem hs_notin, hBcard]
      have := Nat.even_iff.1 he
      omega
    · simp only [A, ite_eq_right he]
      rw [Finset.card_insert_of_notMem hr_notin, hBcard]
      have hmod : n % 2 ≠ 0 := by simpa only [Nat.even_iff] using he
      omega
  have hAroot : ∀ z ∈ A, z ^ n = z + 1 := by
    intro z hz
    by_cases he : Even n
    · simp only [A, ite_eq_left he, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact_mod_cast hr
      · rw [he.neg_pow]
        have hp : (s : ℂ) ^ n = 1 - s := by
          have hp : s ^ n = 1 - s := by linarith
          exact_mod_cast hp
        rw [hp]; ring
      · exact hBroot z hz
    · simp only [A, ite_eq_right he, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact_mod_cast hr
      · exact hBroot z hz
  have hroots := roots_eq_val_of_card hn hAroot hAcard
  intro z
  have hBiff : z ∈ B ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ (n - 1) / 2 ∧
      (z = zr n (U j) ∨ z = conj (zr n (U j))) := by
    constructor
    · intro hz
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨j, hj, hjz⟩ := Finset.mem_image.1 hz
        exact ⟨j, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, Or.inl hjz.symm⟩
      · obtain ⟨j, hj, hjz⟩ := Finset.mem_image.1 hz
        exact ⟨j, (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, Or.inr hjz.symm⟩
    · rintro ⟨j, hj0, hjm, hz | hz⟩
      · exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj0, hjm⟩, hz.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj0, hjm⟩, hz.symm⟩)
  have hmem : z ^ n = z + 1 ↔ z ∈ A := by
    rw [← PDT.FamilyBoundaries.selmer_mem_roots hn, hroots]
    rfl
  rw [hmem]
  by_cases he : Even n <;> simp [A, he, hBiff]

/-- At a fixed admissible level, every candidate modulus equals the one in
any complete chosen family. The proof uses degree exhaustion, not monotonicity. -/
theorem modulus_eq_of_level {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ n + s = 1)
    (hr1 : 1 < r) (hr : r ^ n = r + 1) (U : ℕ → ℝ)
    (hU : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      s < U j ∧ U j < r ∧ G n (U j) = 2 * π * j)
    {j : ℕ} (_hj0 : 1 ≤ j) (_hjm : j ≤ (n - 1) / 2)
    {u : ℝ} (hsu : s < u) (hur : u < r) (huG : G n u = 2 * π * j) :
    u = U j := by
  have hz := level_root hn hs0 hs hr hsu hur huG
  have hcover := root_coverage_of_levels hn hs0 hs1 hs hr1 hr U hU
  rcases (hcover (zr n u)).1 hz.1 with hreal | ⟨_, hreal⟩ | ⟨i, hi0, him, heq | heq⟩
  · have h := congrArg Complex.im hreal
    simp only [Complex.ofReal_im] at h
    linarith [hz.2.1]
  · have h := congrArg Complex.im hreal
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith [hz.2.1]
  · have hui : u = U i := by
      have h := congrArg norm heq
      simpa only [norm_zr (lt_trans hs0 hsu), norm_zr (lt_trans hs0 (hU i hi0 him).1)] using h
    have hGi := (hU i hi0 him).2.2
    rw [← hui, huG] at hGi
    have hij : i = j := by
      have hreal : (i : ℝ) = (j : ℝ) :=
        mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hGi.symm
      exact_mod_cast hreal
    simpa [hij] using hui
  · have hi := level_root hn hs0 hs hr (hU i hi0 him).1
      (hU i hi0 him).2.1 (hU i hi0 him).2.2
    have h := congrArg Complex.im heq
    simp only [Complex.conj_im] at h
    linarith [hz.2.1, hi.2.1]

/-- Every admissible Bohl level has exactly one modulus in the open endpoint
interval. The existential assertion is uniform in the degree and level. -/
theorem level_exists_unique {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ n + s = 1)
    (hr1 : 1 < r) (hr : r ^ n = r + 1) {j : ℕ}
    (hj0 : 1 ≤ j) (hjm : j ≤ (n - 1) / 2) :
    ∃! u : ℝ, s < u ∧ u < r ∧ G n u = 2 * π * j := by
  obtain ⟨U, hU⟩ := exists_modulus_family hn hs0 hs1 hs hr1 hr
  have hlevels : ∀ i, 1 ≤ i → i ≤ (n - 1) / 2 →
      s < U i ∧ U i < r ∧ G n (U i) = 2 * π * i :=
    fun i hi0 him => ⟨(hU i hi0 him).1, (hU i hi0 him).2.1, (hU i hi0 him).2.2.1⟩
  refine ⟨U j, hlevels j hj0 hjm, ?_⟩
  rintro u ⟨hsu, hur, huG⟩
  exact modulus_eq_of_level hn hs0 hs1 hs hr1 hr U hlevels hj0 hjm hsu hur huG

/-- The index threshold determines the location of the unique modulus at
an admissible level, on both sides of the unit circle. -/
theorem level_location {n : ℕ} (hn : 2 ≤ n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hs : s ^ n + s = 1)
    (hr1 : 1 < r) (hr : r ^ n = r + 1) {j : ℕ}
    (hj0 : 1 ≤ j) (hjm : j ≤ (n - 1) / 2) {u : ℝ}
    (hsu : s < u) (hur : u < r) (huG : G n u = 2 * π * j) :
    (1 < u ↔ j ≤ (2 * n - 1) / 6) ∧ (u < 1 ↔ (2 * n - 1) / 6 < j) := by
  obtain ⟨U, hU⟩ := exists_modulus_family hn hs0 hs1 hs hr1 hr
  have hlevels : ∀ i, 1 ≤ i → i ≤ (n - 1) / 2 →
      s < U i ∧ U i < r ∧ G n (U i) = 2 * π * i :=
    fun i hi0 him => ⟨(hU i hi0 him).1, (hU i hi0 him).2.1, (hU i hi0 him).2.2.1⟩
  rw [modulus_eq_of_level hn hs0 hs1 hs hr1 hr U hlevels hj0 hjm hsu hur huG]
  exact (hU j hj0 hjm).2.2.2

/-- **Complete root enumeration.** There are real endpoints and a family of
upper-half-plane roots with distinct moduli. Every root is one of these roots,
its conjugate, the positive endpoint, or (in even degree) the negative endpoint.
The index gives the exact interior/exterior threshold. This statement uses only
standard real and complex operations and is suitable for a Mathlib-only Challenge. -/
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
  obtain ⟨s, hs0, hs1, hs⟩ := exists_s hn
  obtain ⟨r, ⟨hr1, hr⟩, -⟩ := PDT.FamilyBoundaries.family_root_exists_unique hn
  obtain ⟨U, hU⟩ := exists_modulus_family hn hs0 hs1 hs hr1 hr
  let w : ℕ → ℂ := fun j => zr n (U j)
  have hlevels : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      s < U j ∧ U j < r ∧ G n (U j) = 2 * π * j :=
    fun j hj0 hjm => ⟨(hU j hj0 hjm).1, (hU j hj0 hjm).2.1, (hU j hj0 hjm).2.2.1⟩
  have hw : ∀ j, 1 ≤ j → j ≤ (n - 1) / 2 →
      w j ^ n = w j + 1 ∧ 0 < (w j).im ∧ ‖w j‖ = U j :=
    fun j hj0 hjm => level_root hn hs0 hs hr (hlevels j hj0 hjm).1
      (hlevels j hj0 hjm).2.1 (hlevels j hj0 hjm).2.2
  refine ⟨s, r, w, hs0, hs1, hr1, hs, hr, ?_, ?_, ?_⟩
  · intro j hj0 hjm
    refine ⟨(hw j hj0 hjm).1, (hw j hj0 hjm).2.1, ?_⟩
    rw [(hw j hj0 hjm).2.2]
    exact ⟨(hU j hj0 hjm).1, (hU j hj0 hjm).2.1, (hU j hj0 hjm).2.2.2⟩
  · intro i hi0 him j hj0 hjm heq
    rw [(hw i hi0 him).2.2, (hw j hj0 hjm).2.2] at heq
    have hGi := (hlevels i hi0 him).2.2
    rw [heq, (hlevels j hj0 hjm).2.2] at hGi
    have hreal : (i : ℝ) = (j : ℝ) :=
        mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hGi.symm
    exact_mod_cast hreal
  · exact root_coverage_of_levels hn hs0 hs1 hs hr1 hr U hlevels

#print axioms root_enumeration
#print axioms level_exists_unique
#print axioms level_location

end InverseTickEnumeration
