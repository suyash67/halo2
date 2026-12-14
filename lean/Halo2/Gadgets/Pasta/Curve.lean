module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Halo2.Gadgets.Pasta.Primality

/-!
# The Pallas curve

The fields and the group that the ECC chip is defined over, as the Zcash protocol
specification gives them in § 5.4.9.6 "Pallas and Vesta": the base field `𝔽_p`,
the scalar field `𝔽_q`, and the group `ℙ` of points of `y² = x³ + 5`.

The group is Mathlib's group of nonsingular points of a Weierstrass curve, so its
addition is the chord-and-tangent law and the group axioms are Mathlib's theorems.
-/

@[expose] public section

namespace Halo2.Gadgets.Pasta

/-- `p = 2^254 + t_p`, the order of the base field (`q_ℙ` in the protocol specification). -/
def p : ℕ := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001

/-- `q = 2^254 + t_q`, the order of the group, and of the scalar field (`r_ℙ` in the
protocol specification). -/
def q : ℕ := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

/-- `𝔽_p`, the base field. -/
abbrev Fp := ZMod p

/-- `𝔽_q`, the scalar field. -/
abbrev Fq := ZMod q

instance : Fact (Nat.Prime p) := ⟨Pratt.pallasBase_prime⟩
instance : Fact (Nat.Prime q) := ⟨Pratt.vestaBase_prime⟩

/-- The curve `y² = x³ + 5` over the base field. -/
def curve : WeierstrassCurve.Affine Fp := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 5 }

/-- `ℙ`, the group of points of the curve, with the point at infinity as its zero. -/
abbrev Point := curve.Point

/-- A pair of coordinates satisfies `y² = x³ + 5`. -/
def OnCurve (xy : Fp × Fp) : Prop := xy.2 ^ 2 = xy.1 ^ 3 + 5

end Halo2.Gadgets.Pasta
