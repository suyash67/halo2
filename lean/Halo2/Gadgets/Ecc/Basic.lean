module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.GroupTheory.OrderOfElement
public import Halo2.Gadgets.Ecc.Spec

/-!
# The Pallas curve in the coordinates that a circuit holds a point in

What every statement and proof about the ECC chip uses of the curve, in either
direction: the curve equation, the representation of a point by two cells, the
incomplete addition of the specification, and the multiples of a point of the
group's order. Nothing here depends on a circuit or states a gate.

A circuit holds a point as two cells, with the identity as `(0, 0)`, which is
`coords`. That is a faithful representation because no point of the
curve has `x = 0`, since `5` is not a square in the base field. No point has `y = 0`
either, since `-5` is not a cube, so no point other than the identity is its own
negation.

The lemmas that derive the group law from a gate are in `Halo2/Gadgets/Ecc/Sound.lean`,
and those that say the group law satisfies a gate in
`Halo2/Gadgets/Ecc/Assignment.lean`.
-/

@[expose] public section

namespace Halo2.Gadgets.Ecc
open Halo2.Gadgets.Pasta WeierstrassCurve.Affine

/-! ## The base field and the curve equation -/

theorem two_ne_zero : (2 : Fp) ≠ 0 := by
  have h : ((2 : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num [p])
  exact_mod_cast h

theorem three_ne_zero : (3 : Fp) ≠ 0 := by
  have h : ((3 : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num [p])
  exact_mod_cast h

theorem five_ne_zero : (5 : Fp) ≠ 0 := by
  have h : ((5 : ℕ) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by norm_num [p])
  exact_mod_cast h

/-- The order of the base field is not a square modulo `5`. -/
theorem not_isSquare_p_mod_five : ¬IsSquare ((p : ℕ) : ZMod 5) := by
  have h : ((p : ℕ) : ZMod 5) = 2 := by unfold p; decide +kernel
  rw [h]
  decide +kernel

/-- `5` is not a square in the base field, by quadratic reciprocity. -/
theorem not_isSquare_five : ¬IsSquare (5 : Fp) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num)
    (by norm_num [p])
  intro hsq
  exact not_isSquare_p_mod_five (h.mpr (by exact_mod_cast hsq))

/-- `-5` is not a cube in the base field: its power `(p - 1) / 3` is not `1`. -/
theorem neg_five_pow_ne_one : (-5 : Fp) ^ ((p - 1) / 3) ≠ 1 := by
  have e : (-5 : Fp) = ((p - 5 : ℕ) : Fp) := by
    rw [Nat.cast_sub (by norm_num [p]), ZMod.natCast_self]
    norm_num
  rw [e, Ne, Pratt.zmod_pow_eq_one_iff (by norm_num [p]),
    ← Pratt.powMod_eq p 255 _ _ (by norm_num [p])]
  decide +kernel

/-- The negation of a `y`-coordinate on the curve. -/
theorem negY_eq (x y : Fp) : curve.negY x y = -y := by
  simp [negY, curve]

/-- The curve equation of Mathlib is `OnCurve`. -/
theorem equation_iff_onCurve (x y : Fp) : curve.Equation x y ↔ OnCurve (x, y) := by
  rw [equation_iff]
  simp [curve, OnCurve]

/-- No point of the curve has `x = 0`. -/
theorem x_ne_zero_of_onCurve {x y : Fp} (h : OnCurve (x, y)) : x ≠ 0 := by
  rintro rfl
  apply not_isSquare_five
  refine ⟨y, ?_⟩
  simp only [OnCurve] at h
  linear_combination -h

/-- No point of the curve has `y = 0`. -/
theorem y_ne_zero_of_onCurve {x y : Fp} (h : OnCurve (x, y)) : y ≠ 0 := by
  rintro rfl
  have hx := x_ne_zero_of_onCurve h
  simp only [OnCurve] at h
  have h3 : x ^ 3 = -5 := by linear_combination -h
  apply neg_five_pow_ne_one
  rw [← h3, ← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by norm_num [p]]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- `(0, 0)` is not on the curve. -/
theorem not_onCurve_zero : ¬OnCurve ((0, 0) : Fp × Fp) :=
  fun h => x_ne_zero_of_onCurve h rfl

/-- Every point of the curve is nonsingular. -/
theorem nonsingular_iff_onCurve (x y : Fp) : curve.Nonsingular x y ↔ OnCurve (x, y) := by
  rw [nonsingular_iff, equation_iff_onCurve]
  refine ⟨fun h => h.1, fun h => ⟨h, Or.inl ?_⟩⟩
  have hx := x_ne_zero_of_onCurve h
  simp only [curve, zero_mul, mul_zero, add_zero]
  exact (mul_ne_zero three_ne_zero (pow_ne_zero 2 hx)).symm

/-! ## The representation of a point by two cells -/

@[simp]
theorem coords_zero : coords (0 : Point) = (0, 0) := rfl

@[simp]
theorem coords_some {x y : Fp} (h : curve.Nonsingular x y) :
    coords (Point.some x y h) = (x, y) := rfl

/-- A point other than the identity is an affine point. -/
theorem exists_some_of_ne_zero {P : Point} (h : P ≠ 0) :
    ∃ (x y : Fp) (hxy : curve.Nonsingular x y), P = Point.some x y hxy := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd rfl h
  · exact ⟨x, y, hxy, rfl⟩

/-- The coordinates of a point other than the identity are on the curve. -/
theorem onCurve_coords {P : Point} (h : P ≠ 0) : OnCurve (coords P) := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_some_of_ne_zero h
  exact (nonsingular_iff_onCurve x y).mp hxy

/-- Only the identity is held as `(0, 0)`. -/
theorem coords_eq_zero_iff {P : Point} : coords P = (0, 0) ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hP
  exact not_onCurve_zero (h ▸ onCurve_coords hP)

/-- The `x`-coordinate of a point is zero only for the identity. -/
theorem coords_fst_eq_zero_iff {P : Point} : (coords P).1 = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hP
  exact x_ne_zero_of_onCurve (onCurve_coords hP) h

/-- The `y`-coordinate of a point is zero only for the identity. -/
theorem coords_snd_eq_zero_iff {P : Point} : (coords P).2 = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hP
  exact y_ne_zero_of_onCurve (onCurve_coords hP) h

/-- A point is determined by its two cells. -/
theorem coords_injective : Function.Injective coords := by
  intro P Q h
  by_cases hP : P = 0
  · subst hP
    exact (coords_eq_zero_iff.mp h.symm).symm
  · by_cases hQ : Q = 0
    · subst hQ
      exact coords_eq_zero_iff.mp h
    · obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_some_of_ne_zero hP
      obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_some_of_ne_zero hQ
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl

/-- Coordinates on the curve are those of exactly one point, which is not the identity. -/
theorem exists_point_of_onCurve {xy : Fp × Fp} (h : OnCurve xy) :
    ∃ P : Point, P ≠ 0 ∧ coords P = xy :=
  ⟨Point.some xy.1 xy.2 ((nonsingular_iff_onCurve _ _).mpr h), Point.some_ne_zero _, rfl⟩

/-- Cells that hold the identity or coordinates on the curve hold a point. -/
theorem exists_point_of_onCurve_or_zero {xy : Fp × Fp} (h : OnCurve xy ∨ xy = (0, 0)) :
    ∃ P : Point, coords P = xy := by
  rcases h with h | rfl
  · obtain ⟨P, -, hP⟩ := exists_point_of_onCurve h
    exact ⟨P, hP⟩
  · exact ⟨0, rfl⟩

/-- Negation keeps `x` and negates `y`, also for the identity. -/
theorem coords_neg (P : Point) : coords (-P) = ((coords P).1, -(coords P).2) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change ((0 : Fp), (0 : Fp)) = ((0 : Fp), -(0 : Fp))
    rw [neg_zero]
  · rw [Point.neg_some, coords_some, coords_some, negY_eq]

/-- Two points with the same `x`-coordinate are equal or opposite. -/
theorem eq_or_eq_neg_of_coords_fst_eq {P Q : Point} (h : (coords P).1 = (coords Q).1) :
    P = Q ∨ P = -Q := by
  by_cases hP : P = 0
  · subst hP
    exact Or.inl (coords_fst_eq_zero_iff.mp h.symm).symm
  · by_cases hQ : Q = 0
    · subst hQ
      exact Or.inl (coords_fst_eq_zero_iff.mp h)
    · obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_some_of_ne_zero hP
      obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_some_of_ne_zero hQ
      exact Point.X_eq_iff.mp h

/-- No point other than the identity is its own negation. -/
theorem ne_neg_self {P : Point} (hP : P ≠ 0) : P ≠ -P := by
  intro h
  have e := congrArg (fun R => (coords R).2) h
  simp only [coords_neg] at e
  have h2 : (2 : Fp) * (coords P).2 = 0 := by linear_combination e
  rcases mul_eq_zero.mp h2 with h2 | h2
  · exact two_ne_zero h2
  · exact hP (coords_snd_eq_zero_iff.mp h2)

/-! ## The incomplete addition of the specification -/

/-- An incomplete addition that is a point is the sum of its arguments. -/
theorem incompleteAdd_eq_some {P Q R : Point} (h : incompleteAdd (some P) (some Q) = some R) :
    R = P + Q := by
  by_cases c : P = 0 ∨ Q = 0 ∨ P = Q ∨ P = -Q
  · rw [show incompleteAdd (some P) (some Q) = none from ite_eq_left c] at h
    cases h
  · rw [show incompleteAdd (some P) (some Q) = some (P + Q) from ite_eq_right c] at h
    exact (Option.some.inj h).symm

/-- An incomplete addition that is a point is not the identity. -/
theorem incompleteAdd_ne_zero {P Q R : Point} (h : incompleteAdd (some P) (some Q) = some R) :
    R ≠ 0 := by
  by_cases c : P = 0 ∨ Q = 0 ∨ P = Q ∨ P = -Q
  · rw [show incompleteAdd (some P) (some Q) = none from ite_eq_left c] at h
    cases h
  · obtain rfl := incompleteAdd_eq_some h
    exact fun e => c (Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left e))))

/-! ## Multiples of a point of the group's order -/

/-- A point other than the identity that the group order annihilates has that
order. -/
theorem addOrderOf_eq_q {B : Point} (hB : B ≠ 0) (order : q • B = 0) : addOrderOf B = q :=
  addOrderOf_eq_prime order hB

/-- A multiple of a point of the group's order is the identity exactly when the
order divides the scalar. -/
theorem zsmul_eq_zero_iff_dvd {B : Point} (hB : B ≠ 0) (order : q • B = 0) {s : ℤ} :
    s • B = 0 ↔ ((q : ℕ) : ℤ) ∣ s := by
  rw [← addOrderOf_eq_q hB order]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.symm

end Halo2.Gadgets.Ecc
