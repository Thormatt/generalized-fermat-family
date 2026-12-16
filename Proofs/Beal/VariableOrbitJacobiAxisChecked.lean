module

public import Proofs.Beal.VariableOrbitJacobiAxisTable
import Mathlib.Tactic

/-! # A finite axis check for every odd prime in all odd-order residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisChecked
open VariableOrbitJacobiCheck (all one)
open VariableOrbitJacobiAxisTable (value factor)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceProfile (Axis)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- Test the possible odd prime divisors of one nonzero coordinate divided by p.
The loop only visits the given residue class. -/
def eligible (p r v : ℕ) (bad : List ℕ) (j : ℕ) : Bool :=
  let l := r + p*(j-1)
  decide (v%l ≠ 0 ∨ l%2 ≠ 1 ∨ ¬l.Prime ∨ l ∈ bad)

def clear (p r v : ℕ) (bad : List ℕ) : Bool :=
  v != 0 && all (eligible p r v bad) (v/p+1)

def active (p d r : ℕ) : Bool :=
  r^d%p == 1 && all (fun j => r^j%p != 1) (d-1)

def row (p : ℕ) (bad : List ℕ) (d r : ℕ) : Bool :=
  if active p d r then
    clear p r (value p d r 1 / p) bad || clear p r (value p d r 2 / p) bad
  else true

def degree (p : ℕ) (bad : List ℕ) (d : ℕ) : Bool :=
  if 1<d ∧ (p-1)%d=0 ∧ d%2=1 then all (row p bad d) (p-1) else true

def check (p : ℕ) (bad : List ℕ) : Bool := all (degree p bad) (p-1)

theorem checked {f : ℕ → Bool} {n : ℕ} (h : ∀ j, 0<j → j≤n → f j) : all f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [all,Bool.and_eq_true]
    exact ⟨h _ (by omega) le_rfl,ih fun j pos le => h j pos (by omega)⟩

variable {p q d v : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {L : ℕ → ℕ} {bad : List ℕ}
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

omit hp in
theorem misses (odd : Odd q) (good : q ∉ bad) (h : clear p (q%p) v bad) : ¬ q ∣ v := by
  rw [clear,Bool.and_eq_true,bne_iff_ne] at h
  intro dv
  have hi := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) dv
  have e := one h.2 (Nat.succ_pos (q/p)) (Nat.succ_le_succ (Nat.div_le_div_right hi))
  dsimp only [eligible] at e
  rw [Nat.succ_sub_one,Nat.mod_add_div,decide_eq_true_eq] at e
  exact good (((e.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd dv))).resolve_left
    (not_not.mpr (Nat.odd_iff.mp odd))).resolve_left (not_not.mpr hq.out))

omit hq in
theorem activated (ord : orderOf (q:P)=d) : active p d (q%p) := by
  have e (j : ℕ) : (q%p)^j%p=1 ↔ (q:P)^j=1 := by
    rw [←ZMod.val_one (n:=p),←Function.Injective.eq_iff (ZMod.val_injective p)
        (a:=(q:P)^j) (b:=1),←Nat.cast_pow,ZMod.val_natCast,Nat.pow_mod q j p]
  rw [active,Bool.and_eq_true,beq_iff_eq,e]
  refine ⟨(IsPrimitiveRoot.iff_orderOf.mpr ord).pow_eq_one,checked fun j lo hi => ?_⟩
  rw [bne_iff_ne,ne_eq,e]
  intro eq
  have u := Nat.le_of_dvd lo (orderOf_dvd_of_pow_eq_one eq)
  omega

theorem available (h : check p bad) (ne : p≠q) (odd : Odd q) (good : q ∉ bad)
    (ord : orderOf (q:P)=d) (long : 1<d) (hd : Odd d) :
    ∃ y : ℕ, ¬ q ∣ value p d (q:P).val y / p := by
  have dv : d ∣ p-1 := ord ▸ VariableOrbitRayOddPeriod.period_dvd ne
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) dv
  have e := one h (by omega : 0<d) le
  rw [degree,ite_eq_left ⟨long,Nat.mod_eq_zero_of_dvd dv,Nat.odd_iff.mp hd⟩] at e
  have ran := one e (ZMod.val_pos.mpr (VariableOrbitRayOddGeneral.away ne))
    (Nat.le_sub_one_of_lt (q:P).val_lt)
  rw [row,ZMod.val_natCast,ite_eq_left (activated ord),Bool.or_eq_true] at ran
  rw [ZMod.val_natCast]
  exact ran.elim (fun x => ⟨1,misses odd good x⟩) (fun x => ⟨2,misses odd good x⟩)

theorem axis (h : check p bad) (large : 2<p) (ne : p≠q) (odd : Odd q) (good : q ∉ bad)
    (ord : orderOf (q:P)=d) (hd : Odd d) (test : Certificate q (-1:U) L) : Axis p q d := by
  have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos (VariableOrbitRayOddPeriod.period_dvd ne)
    (Nat.sub_pos_of_lt hp.out.one_lt)
  by_cases split : d=1
  · rw [split] at ord ⊢
    exact VariableOrbitJacobiAxisDivide.split large odd (orderOf_eq_one_iff.mp ord) test
  have long : 1<d := by omega
  obtain ⟨y,hy⟩ := available h ne odd good ord long hd
  by_contra no
  exact hy (factor ne ord long y (VariableOrbitJacobiAxisFixed.divides ne odd ord rfl test no _))

#print axioms available
#print axioms axis
end
end Proofs.Beal.VariableOrbitJacobiAxisChecked
