module

public import Proofs.Beal.VariableOrbitGeneralSafe
public import Proofs.Beal.VariableOrbitSafeTrace
public import Proofs.Beal.VariableOrbitUniversalLocal
import Mathlib.Tactic

/-! # The determinant and two quadratic tests for all safe residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralTrace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitUniversalTrace (Pass)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitSafeTrace (moment)
variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1)
    (large : q<p) (odd : Odd q)
local notation "d₀" => orderOf (q:ZMod p)

include safe large

theorem degree (od : Odd d₀) : d₀=r := by
  have gt := hq.out.one_lt
  have nz : (q:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hq.out.pos large)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [show p-1=2*r by omega] at d
  have f := (Nat.coprime_two_left.mpr od).symm.dvd_of_dvd_mul_left d
  apply (hr.out.eq_one_or_self_of_dvd _ f).resolve_left
  intro eq
  have e := congrArg ZMod.val (orderOf_eq_one_iff.mp eq)
  rw [ZMod.val_natCast_of_lt large,ZMod.val_one] at e
  omega

include ro odd

omit hr in
theorem symbol : Odd d₀ ↔ legendreSym q (-(p:ℤ))=1 := by
  have mod : p%4=3 := by obtain ⟨k,hk⟩ := ro;omega
  have ne : q≠2 := by obtain ⟨k,hk⟩ := odd;omega
  have nz : (q:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hq.out.pos large)
  rw [←VariableOrbitPrimeSigns.flip mod ne,legendreSym.eq_one_iff' p nz,
    ZMod.euler_criterion p nz,show p/2=r by omega]
  constructor
  · intro od
    have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [show p-1=2*r by omega] at d
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.coprime_two_left.mpr od).symm.dvd_of_dvd_mul_left d)
  · exact fun e => ro.of_dvd_nat (orderOf_dvd_of_pow_eq_one e)

include ord in
theorem criterion {g : ZMod q} (hg : IsPrimitiveRoot g (q-1)) :
    Pass p q ↔ legendreSym q (-(p:ℤ))=1 ∧ moment p q≠0 ∧ ¬ (q:ℤ) ∣ D p odd g := by
  have high : 7≤p := by have := hr.out.two_le;obtain ⟨k,hk⟩ := ro;omega
  have h : VariableAwayFields.Range p q := ⟨large.ne,by omega⟩
  rw [VariableOrbitUniversalLocal.reduced h odd,←symbol safe ro large odd,
    VariableOrbitGeneralSafe.determinant safe ro ord large odd hg]
  constructor
  · rintro ⟨det,axis,_⟩
    have od : Odd d₀ := by
      obtain ⟨y,ok⟩ := axis
      exact Nat.not_even_iff_odd.mp fun ev => ok (VariableOrbitJacobiAxisFold.even ev y)
    rw [degree safe large od] at axis
    exact ⟨od,(VariableOrbitSafeTrace.criterion safe ro large).mp axis,det⟩
  · rintro ⟨od,m,det⟩
    refine ⟨det,?_,fun _ bad => False.elim (bad high ?_)⟩
    · rw [degree safe large od]
      exact (VariableOrbitSafeTrace.criterion safe ro large).mpr m
    · rw [degree safe large od];omega

#print axioms degree
#print axioms symbol
#print axioms criterion

end
end Proofs.Beal.VariableOrbitGeneralTrace
