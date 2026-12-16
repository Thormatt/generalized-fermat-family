module

public import Proofs.Beal.VariableOrbitRaySlopeRows

/-! # Natural arithmetic for the two affine coefficients

A powering routine is specified by its residue in Z/q². The two natural
outputs give the offset and derivative modulo q. Subtraction is arranged
so that truncation at zero never changes the result.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeNat
open VariableOrbitRaySlopeChart VariableOrbitRaySlopeLift

def Spec (q : ℕ) (pow : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (pow n : ZMod (q^2)) = (n : ZMod (q^2))^q

def diff (q a b : ℕ) : ℕ := (a + q - b%q)%q

def value (x y t : ℕ) : ℕ := (t+x)*(1+t*y)
def derivative (x y t : ℕ) : ℕ := 1+x*y+2*t*y

def coeff (q : ℕ) (pow : ℕ → ℕ) (r : ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  let l := value r.1 r.2 t
  let u := value r.2 r.1 t
  (diff (q^2) (pow l * u) (pow u * l) / q,
    diff q (l * derivative r.2 r.1 t) (u * derivative r.1 r.2 t))

variable {q : ℕ} [hq : Fact q.Prime] {pow : ℕ → ℕ}

theorem diff_eq {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    (diff n a b : ZMod n) = (a : ZMod n) - b := by
  have h : b%n ≤ a+n := (Nat.mod_lt _ hn).le.trans (Nat.le_add_left _ _)
  rw [diff, ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]

theorem diff_val {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    diff n a b = ((a : ZMod n) - b).val := by
  rw [←diff_eq hn,ZMod.val_natCast_of_lt (show diff n a b < n from Nat.mod_lt _ hn)]

theorem first (spec : Spec q pow) (r : ℕ × ℕ) {t : ℕ} (ht : t < q) :
    ((coeff q pow r t).1 : ZMod q) = offset q r.1 r.2 t := by
  dsimp only [coeff,offset,high]
  rw [ZMod.val_natCast_of_lt ht,diff_val (pow_pos hq.out.pos 2),Nat.cast_mul,Nat.cast_mul,
    spec, spec]
  simp only [difference,value,lin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]

theorem second (pow : ℕ → ℕ) (r : ℕ × ℕ) (t : ℕ) :
    ((coeff q pow r t).2 : ZMod q) = slope q r.1 r.2 t := by
  dsimp only [coeff,slope]
  rw [diff_eq hq.out.pos]
  simp only [map_natCast,value,derivative,lin,der,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat]

end Proofs.Beal.VariableOrbitRaySlopeNat

#print axioms Proofs.Beal.VariableOrbitRaySlopeNat.first
#print axioms Proofs.Beal.VariableOrbitRaySlopeNat.second
