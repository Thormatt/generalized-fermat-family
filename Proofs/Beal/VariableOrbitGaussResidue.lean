module

public import Proofs.Beal.VariableOrbitGaussCharacter
import Mathlib.Tactic

/-! # One lift of the character in all rotated residue maps -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussResidue
noncomputable section
set_option maxHeartbeats 550000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [CommRing R] {z : R} {w : ZMod q}

omit hp in
theorem fixed (hz : IsPrimitiveRoot z p) (dv : p ∣ q-1) (n : ℕ) :
    (z^n)^q = z^n := by
  have e := (hz.pow_eq_one_iff_dvd (q-1)).mpr dv
  have f : z^q=z := by
    have h := congrArg (fun t : R => t*z) e
    simpa only [← pow_succ,Nat.sub_add_cancel hq.out.one_lt.le,one_mul] using h
  rw [pow_right_comm,f]

theorem rotate (hw : IsPrimitiveRoot w p) (b i : (ZMod p)ˣ) :
    w ^ ((↑(b*i):ZMod p).val) = (w^(b:ZMod p).val)^(i:ZMod p).val := by
  rw [Units.val_mul,ZMod.val_mul,←pow_eq_pow_mod _ hw.pow_eq_one,pow_mul]

theorem character (hz : IsPrimitiveRoot z p) (hw : IsPrimitiveRoot w p)
    (dv : p ∣ q-1) (b : (ZMod p)ˣ) :
    ∃ c : (ZMod q)ˣ →* Rˣ, c ≠ 1 ∧ (∀ x, (c x:R)^q=(c x:R)) ∧
      ∀ (i : (ZMod p)ˣ) (φ : R →+* ZMod q), φ z = w ^ ((↑(b*i):ZMod p).val) →
        ∀ x : (ZMod q)ˣ, φ (c x) * ((x:ZMod q)^((q-1)/p))^((i:ZMod p).val)=1 := by
  have hb : (b:ZMod p).val.Coprime p :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val];exact b.isUnit)
  obtain ⟨c,nc,hc⟩ := VariableOrbitGaussCharacter.lift hz (hw.pow_of_coprime _ hb) dv
  refine ⟨c,nc,?_,?_⟩
  · intro x
    obtain ⟨n,h,_⟩ := hc x
    rw [h,fixed hz dv]
  · intro i φ hφ x
    obtain ⟨n,h,e⟩ := hc x
    rw [h,map_pow,hφ,rotate hw,pow_right_comm _ _ n,←mul_pow,e,one_pow]

#print axioms character
end
end Proofs.Beal.VariableOrbitGaussResidue
