module

public import Proofs.Beal.VariableOrbitTraceFamily
public import Proofs.Beal.VariableOrbitChainLifts
import Mathlib.Tactic

/-! # Every sufficiently large prime in these progressions passes the candidate tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTraceLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitChainAdmissible (M)
open VariableOrbitHalfAdmissible (P equation)
open VariableOrbitHalfProgression (Family)
open VariableOrbitProgressionProjection (project sign signs)
open VariableOrbitProgressionAll (Candidate)
open VariableOrbitChainLifts (allowed)
open VariableOrbitProgressionExceptions (reduction)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitSafeTrace (moment)

variable {p q b : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {x : ZMod (q^2)}
    (large : 7≤q) (hx : x ∈ allowed q) (f : Family q b x)
include large

theorem nonzero {d : ℕ} (mod : p%4=3) (odd : Odd d) (ne : moment p q ≠ 0) :
    ∃ y : ZMod p, score q d y≠0 := by
  by_contra! empty
  have zero := project empty (sign q)
  simp only [signs mod odd,mul_left_comm _ (-2:ZMod q),←mul_sum] at zero
  have t : (2:ZMod q) ≠ 0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (mul_ne_zero (neg_ne_zero.mpr t) ne) zero

include f
omit hq in
theorem primes :
    {p : ℕ | p.Prime ∧ b≤p ∧ b ≡ p [MOD M q]}.Infinite := by
  have mod : 0<M q := by
    unfold M
    have fact := Nat.factorial_pos q
    have pos : 0<q := by omega
    positivity
  have cop : b.Coprime (M q) := by
    by_contra h
    obtain ⟨l,pl,db,dm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨n,_,_,no⟩ := f.allowed l pl
    rw [equation f.mod] at no
    exact no (dvd_add db (dvd_mul_of_dvd_left dm _))
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,hp,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq (max N b) mod.ne' cop
  exact ⟨p,⟨pr,by omega,e.symm⟩,by omega⟩

include hx

theorem local_tests (size : q^(q-2)≤b) (gt : b≤p) (same : b ≡ p [MOD M q]) :
    (p:ZMod (q^2))=x ∧ Candidate p q := by
  obtain ⟨n,en⟩ := same.dvd'
  have ep : p=P q b n := by rw [equation f.mod];omega
  have a : (p:ZMod (q^2))=x := by rw [ep,f.residue]
  have mod : p%4=3 := by have := (f.side n).1;omega
  obtain ⟨red,ax,ram⟩ := (VariableOrbitChainLifts.mem x).mp hx
  have cls : (p:ZMod q)= -1 := by rw [←map_natCast (reduction q),a,red]
  have lt := lt_of_lt_of_le f.start gt
  have degree := VariableOrbitProgressionOrder.odd (by omega) lt mod cls
  have bound := VariableOrbitRayShiftLarge.enough (hq.out.odd_of_ne_two (by omega)) degree
    (size.trans gt)
  have nz : moment p q ≠ 0 := by subst p; exact f.trace n
  exact ⟨a,⟨by omega,lt,cls,degree,bound,nonzero large mod degree nz⟩,
    by rwa [a],by rwa [a]⟩

#print axioms nonzero
#print axioms primes
#print axioms local_tests

end
end Proofs.Beal.VariableOrbitTraceLocal
