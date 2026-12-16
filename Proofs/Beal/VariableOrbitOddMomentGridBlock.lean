module

public import Proofs.Beal.VariableOrbitOddMomentGridTest
import Mathlib.Tactic

/-! # Reduction to six residue blocks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridBlock
open VariableOrbitOddMomentGridTest VariableOrbitOddMomentGridNat
open VariableOrbitOddMomentFinite (lookup)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {q H a r m : ℕ} {up add : Bool} {T : ℕ → ℕ}

theorem valid (qs : q=5 ∨ q=7) (mem : (r,m) ∈ pool q) :
    0<r ∧ r∣q-1 ∧ 0<m ∧ m<q ∧ r*m∣6 ∧ m∣width q := by
  rcases qs with rfl | rfl <;> simp [pool] at mem <;>
    rcases mem with h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> decide

theorem remH (dv : r*m∣6) (z : ℕ)
    (eq : z ≡ H [MOD (q-1)*(q*6)]) :
    (z/r)%(q*m*(q-1)) = (H/r)%(q*m*(q-1)) := by
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self H]
  apply congrArg (· / r)
  apply Nat.ModEq.of_dvd _ eq
  rw [show r*(q*m*(q-1)) = (q-1)*(q*(r*m)) by ring]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ dv)

theorem hit (qs : q=5 ∨ q=7) (pr : q.Coprime H) (aux : (q-2).Coprime H)
    (dv : q-1∣H) (cop : (q-1).Coprime a) (ok : grid q up add T = true) :
    ∃ r m : ℕ, 0<r ∧ r∣q-1 ∧ 0<m ∧ m<q ∧
      sumBand q T up add (quotient q up add)
        ((H/r)%(q*m*(q-1))) ((a*r)%(m*(q-1))) m ≠ 0 ∧
      sumBox q T up add (quotient q up add) ((a*r)%(m*(q-1))) m = 0 := by
  have ql : 2 < q := by omega
  let i := (H/(q-1))%(q*6)
  let z := (q-1)*i
  have eq : z ≡ H [MOD (q-1)*(q*6)] := by
    have w := (Nat.mod_modEq (H/(q-1)) (q*6)).mul_left' (q-1)
    rw [Nat.mul_div_cancel' dv] at w
    exact w
  have nh : z%q ≠ 0 := by
    intro e
    have d : q∣H := (eq.dvd_iff (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp
      (Nat.dvd_of_mod_eq_zero e)
    have := pr.eq_one_of_dvd d
    omega
  have nx : ¬ (q=5 ∧ z%3=0) := by
    rintro ⟨rfl,e⟩
    have d : 3∣H := (eq.dvd_iff (by decide : 3 ∣ (5-1)*(5*6))).mp
      (Nat.dvd_of_mod_eq_zero e)
    have t := aux.eq_one_of_dvd d
    omega
  have wi : 0 < width q*(q-1) := by rcases qs with rfl|rfl <;> decide
  let y := a%(width q*(q-1))
  have cy : Nat.gcd (q-1) y = 1 := by
    rw [Nat.gcd_rec,show y%(q-1)=a%(q-1) from
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),←Nat.gcd_rec]
    exact cop
  unfold grid at ok
  have g := lookup ok (show i<q*6 from Nat.mod_lt _ (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  have u := lookup (g.resolve_left (not_or.mpr ⟨nh,nx⟩)) (show y<width q*(q-1) from Nat.mod_lt _ wi)
  simp only [Bool.or_eq_true,bne_iff_ne,List.any_eq_true] at u
  obtain ⟨⟨r,m⟩,mem,t⟩ := u.resolve_left (not_not.mpr cy)
  obtain ⟨rp,rd,mp,mq,sd,mw⟩ := valid qs mem
  have ya : y ≡ a [MOD m*(q-1)] :=
    (Nat.mod_modEq a (width q*(q-1))).of_dvd (mul_dvd_mul_right mw _)
  have eqy : (y*r)%(m*(q-1))=(a*r)%(m*(q-1)) := ya.mul_right r
  change tryCut q up add T z y (r,m) = true at t
  simp only [tryCut,remH sd z eq,eqy,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at t
  exact ⟨r,m,rp,rd,mp,mq,t⟩

#print axioms hit

end Proofs.Beal.VariableOrbitOddMomentGridBlock
