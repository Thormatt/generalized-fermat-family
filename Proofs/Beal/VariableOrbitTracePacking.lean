module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # A quantitative bound on any one subset sum with distinct nonzero weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTracePacking
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {A : Type*} [DecidableEq A] {K : Type*} [AddCommGroup K] [DecidableEq K]
    {S : Finset A} {w : A → K}

def flip (u : Finset A) (i : A) : Finset A :=
  if i ∈ u then u.erase i else insert i u

theorem twice (u : Finset A) (i : A) : flip (flip u i) i=u := by
  by_cases h : i ∈ u
  · simp [flip,h]
  simp [flip,h]

theorem within {u : Finset A} (hu : u⊆S) {i : A} (hi : i ∈ S) : flip u i ⊆ S := by
  unfold flip
  split
  · exact (erase_subset _ _).trans hu
  exact insert_subset hi hu

omit [DecidableEq K] in
theorem difference (u : Finset A) (i : A) (w : A → K) :
    ∑ j ∈ flip u i, w j = (∑ j ∈ u, w j) + if i ∈ u then -w i else w i := by
  by_cases h : i ∈ u
  · rw [flip,ite_eq_left h,ite_eq_left h,←sub_eq_add_neg]
    exact (eq_sub_iff_add_eq.mpr (sum_erase_add u w h))
  rw [flip,ite_eq_right h,ite_eq_right h,sum_insert h,add_comm]

def fiber (S : Finset A) (w : A → K) (a : K) :=
  S.powerset.filter (fun u => ∑ j ∈ u, w j = a)

def good (S : Finset A) (w : A → K) (a : K) :=
  S.powerset.filter (fun u => ∑ j ∈ u, w j ≠ a)

variable (nz : ∀ i ∈ S, w i ≠ 0) (inj : Set.InjOn w S)
include nz inj

/-- For each exceptional subset change one bit, recording its old value.
The resulting nonexceptional subset and old value determine the change. -/
theorem packing (a : K) :
    (fiber S w a).card * S.card ≤ (good S w a).card * 2 := by
  let f : Finset A × A → Finset A × Bool := fun (u,i) => (flip u i,decide (i ∈ u))
  have maps : Set.MapsTo f (↑(fiber S w a ×ˢ S)) (↑(good S w a ×ˢ (univ : Finset Bool))) := by
    rintro ⟨u,i⟩ h
    obtain ⟨hu,hi⟩ := mem_product.mp h
    obtain ⟨hs,e⟩ := mem_filter.mp hu
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (within (mem_powerset.mp hs) hi),?_⟩,mem_univ _⟩
    change (∑ j ∈ flip u i, w j) ≠ a
    rw [difference,e]
    split <;> simp [nz i hi]
  have one : Set.InjOn f ↑(fiber S w a ×ˢ S) := by
    rintro ⟨u,i⟩ h ⟨v,j⟩ k eq
    obtain ⟨hu,hi⟩ := mem_product.mp h
    obtain ⟨hv,hj⟩ := mem_product.mp k
    have fst : flip u i = flip v j := congrArg Prod.fst eq
    have snd : decide (i ∈ u) = decide (j ∈ v) := congrArg Prod.snd eq
    have e := congrArg (fun z : Finset A => ∑ t ∈ z, w t) fst
    rw [difference,difference,(mem_filter.mp hu).2,(mem_filter.mp hv).2] at e
    have same : w i = w j := by
      by_cases x : i ∈ u <;> by_cases y : j ∈ v <;> simp [x,y] at snd e <;> exact e
    have ij : i=j := inj hi hj same
    subst j
    rw [←twice u i,fst,twice]
  simpa only [card_product,card_univ,Fintype.card_bool] using card_le_card_of_injOn f maps one

theorem bound (a : K) :
    (S.card+2)*(fiber S w a).card ≤ 2*2^S.card := by
  have t := packing nz inj a
  have total : (fiber S w a).card + (good S w a).card=2^S.card := by
    rw [fiber,good,←card_powerset]
    exact card_filter_add_card_filter_not _
  rw [←total,add_mul,mul_comm S.card]
  omega

#print axioms twice
#print axioms difference
#print axioms packing
#print axioms bound

end
end Proofs.Beal.VariableOrbitTracePacking
