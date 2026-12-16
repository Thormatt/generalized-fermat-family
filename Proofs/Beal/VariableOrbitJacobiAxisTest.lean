module

public import Proofs.Beal.VariableOrbitJacobiAxisFold
public import Proofs.Beal.VariableOrbitJacobiInfinity
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # Exact criterion for the axis in the presence of conjugation weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisTest
open Finset
open VariableOrbitJacobiRowTest (row fixed two)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitJacobiAxisFold (score trace_zero)
open VariableOrbitJacobiAxisPolynomial (formula)
open VariableOrbitRayOrbitSum (phase add)
open VariableOrbitRayAxisOrbit (target traced)
open VariableOrbitRayTraceProfile (Axis)
open VariableOrbitRayFourier (residue)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {L : ℕ → ℕ}
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem detect (odd : Odd q) (test : Certificate q (-1:U) L)
    {v : P → Q} (neg : ∀ i, v (-i)= -v i) (rel : Relations v) : ∀ i, v i=0 := by
  let f : U → Q := fun j => v ((j:P)⁻¹)
  have nf (j : U) : f (-j)= -f j := by simp only [f,Units.val_neg,inv_neg,neg]
  have zero (b : U) : row f b=0 := by
    rw [row,←rel (b:P)⁻¹ (inv_ne_zero b.ne_zero)]
    apply Fintype.sum_of_injective (fun i : U => (i:P)) Units.val_injective
    · intro i ni
      have zi : i=0 := by
        by_contra nz
        exact ni ⟨Units.mk0 i nz,rfl⟩
      rw [zi,residue,ZMod.val_zero,Nat.cast_zero,zero_mul]
    intro i
    dsimp only [f]
    rw [Units.val_div_eq_div_val,inv_div,div_eq_mul_inv,mul_comm (i:P)]
  intro i
  have e : -v i=v i := by
    by_cases ni : i=0
    · subst i
      simpa using (neg 0).symm
    let j := Units.mk0 i ni
    have t := fixed odd test nf zero j⁻¹
    rw [mul_neg_one,nf] at t
    simpa only [f,Units.val_inv_eq_inv_val,inv_inv,Units.val_mk0,j] using t
  apply mul_left_cancel₀ (two odd)
  rw [mul_zero,two_mul,←neg_eq_iff_add_eq_zero]
  exact e

theorem anti (hw : IsPrimitiveRoot w p) (i : P) :
    traced q w (-i)= -traced q w i := by
  have : CharP K q := charP_of_injective_ringHom (algebraMap Q K).injective q
  have e : phase w (-i)=(phase w i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←add hw.pow_eq_one]
    simp [phase]
  have nz : phase w i≠0 := pow_ne_zero _ (hw.ne_zero hp.out.ne_zero)
  rw [traced,traced,e,formula q (inv_ne_zero nz),formula q nz,inv_inv,
    ←map_neg,neg_sub]

theorem root (ne : p≠q) (ord : orderOf (q:P)=d) :
    ∃ w : GaloisField q d, IsPrimitiveRoot w p := by
  have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos
    (VariableOrbitRayOddPeriod.period_dvd ne) (Nat.sub_pos_of_lt hp.out.one_lt)
  have per := IsPrimitiveRoot.iff_orderOf.mpr ord
  have dv : p ∣ Nat.card (GaloisField q d)ˣ := by
    rw [Nat.card_units,GaloisField.card _ _ pos.ne',←ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.one_le_pow _ _ hq.out.pos),Nat.cast_pow,Nat.cast_one,per.pow_eq_one,sub_self]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=(GaloisField q d)ˣ) p dv
  exact ⟨u,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

theorem reduce (ne : p≠q) (ord : orderOf (q:P)=d) :
    (¬ Axis p q d) ↔
      ∀ w : GaloisField q d, IsPrimitiveRoot w p → Relations (fun i : P => traced q w i) := by
  have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos
    (VariableOrbitRayOddPeriod.period_dvd ne) (Nat.sub_pos_of_lt hp.out.one_lt)
  have short : VariableOrbitRayAxisLaurent.short q (q:P).val p :=
    Or.inl (ZMod.natCast_zmod_val _).symm
  simp only [Axis,not_exists,not_not]
  constructor
  · intro h x hx
    exact (VariableOrbitRayAxisTest.criterion hx short (GaloisField.finrank q pos.ne')).mpr h
  · intro h
    obtain ⟨x,hx⟩ := root ne ord
    exact (VariableOrbitRayAxisTest.criterion hx short (GaloisField.finrank q pos.ne')).mp (h x hx)

theorem invisible (ne : p≠q) (ord : orderOf (q:P)=d)
    (empty : ∀ y : P, score q d y=0) : ¬ Axis p q d := by
  have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos
    (VariableOrbitRayOddPeriod.period_dvd ne) (Nat.sub_pos_of_lt hp.out.one_lt)
  have : NeZero d := ⟨pos.ne'⟩
  apply (reduce ne ord).mpr
  intro x hx
  have h := (trace_zero (IsPrimitiveRoot.iff_orderOf.mpr ord) hx ne
    (GaloisField.finrank q pos.ne')).mpr empty
  intro b _
  simp only [h,mul_zero,sum_const_zero]

theorem criterion (ne : p≠q) (odd : Odd q) (ord : orderOf (q:P)=d)
    (test : Certificate q (-1:U) L) : Axis p q d ↔ ∃ y : P, score q d y≠0 := by
  constructor
  · intro ax
    by_contra! empty
    exact invisible ne ord empty ax
  · rintro ⟨y,nonzero⟩
    by_contra no
    have pos : 0<d := ord ▸ Nat.pos_of_dvd_of_pos
      (VariableOrbitRayOddPeriod.period_dvd ne) (Nat.sub_pos_of_lt hp.out.one_lt)
    have : NeZero d := ⟨pos.ne'⟩
    obtain ⟨x,hx⟩ := root ne ord
    have e := detect odd test (anti hx) ((reduce ne ord).mp no x hx)
    exact nonzero ((trace_zero (IsPrimitiveRoot.iff_orderOf.mpr ord) hx ne
      (GaloisField.finrank q pos.ne')).mp e y)

#print axioms detect
#print axioms anti
#print axioms root
#print axioms reduce
#print axioms invisible
#print axioms criterion
end
end Proofs.Beal.VariableOrbitJacobiAxisTest
