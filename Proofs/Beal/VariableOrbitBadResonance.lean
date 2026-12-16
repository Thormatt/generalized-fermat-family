module

public import Proofs.Beal.VariableOrbitBadShift
public import Proofs.Beal.VariableSplitTameSeries
public import Proofs.Beal.VariableSplitMulti
import Mathlib.Tactic

/-! # The two tame exponents at a local division

At a zero shift, changing the local preimage by a power of T leaves
its character unchanged. A global class fixed after n divisions then
imposes the exponent g^(n+1) at its local preimage. The last nonzero
torsion character imposes g^k independently. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBadResonance
open VariableSplitThirdChain VariableSplitTameSeries VariableOrbitBadShift
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {G H C : Type*} [CommGroup G] [CommGroup H] [CommGroup C]
    {q k g n : ℕ} (ρ s : G →* G) (conj : ∀ x, s (ρ x) = ρ^[g] (s x))

section Series
include conj

theorem move (x : G) : D ρ (series ρ g (s x))=s (D ρ x) := by
  rw [telescope,D_apply,map_div,conj]

theorem cancel (n : ℕ) (x : G) :
    (D ρ)^[n] ((series ρ g)^[n] (s x))=s ((D ρ)^[n] x) := by
  have c : Function.Commute (D ρ) (series ρ g) := by
    intro y
    rw [D_apply,D_apply,map_div,(commute ρ g) y]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (D ρ),Function.iterate_succ_apply (series ρ g),
      c.iterate_right n,move ρ s conj,ih,Function.iterate_succ_apply]

theorem fixed (inj : Function.Injective (D ρ)) (x : G)
    (hx : s ((D ρ)^[n] x)=(D ρ)^[n] x) : (series ρ g)^[n] (s x)=x :=
  inj.iterate n ((cancel ρ s conj n x).trans hx)

end Series

theorem transport (R : H →* H) (i : G →* H) (c : ∀ x, i (ρ x)=R (i x))
    (g : ℕ) (x : G) : i (series ρ g x)=series R g (i x) := by
  induction g with
  | zero => exact map_one i
  | succ g ih => rw [step,step,map_mul,c,ih]

include conj in
theorem localized (inj : Function.Injective (D ρ)) (R u : H →* H) (i : G →* H)
    (turn : ∀ x, i (ρ x)=R (i x)) (compat : ∀ x, i (s x)=u (i x))
    (x : G) (hx : s ((D ρ)^[n] x)=(D ρ)^[n] x) :
    (series R g)^[n] (u (i x))=i x := by
  have e : Function.Semiconj i (series ρ g) (series R g) := transport ρ R i turn g
  rw [←compat,←e.iterate_right n,fixed ρ s conj inj x hx]

section Resonance
variable {χ : G →* C} {T W : G} (h : Top q k (D ρ) χ T W)
    (inv : ∀ x, χ (ρ x)=χ x)
include inv

theorem values (g n : ℕ) (x : G) : χ ((series ρ g)^[n] x)=χ x^(g^n:ℕ) := by
  induction n with
  | zero => rw [pow_zero,pow_one,Function.iterate_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply',value ρ χ inv,ih,←pow_mul,pow_succ]

include h conj

theorem last (fix : s T=T) : χ (s W) ^ (g^k:ℕ)=χ W := by
  rw [←values ρ inv]
  apply h.equal
  rw [cancel ρ s conj,h.lift,fix]

/-- A local preimage has the weight of the next global division even
when no such global division exists. -/
theorem preimage (pos : 0 < k) {P Y : G}
    (stable : (series ρ g)^[n] (s P)=P) (pre : P=D ρ Y) :
    χ (s Y) ^ (g^(n+1):ℕ)=χ Y := by
  have c : Function.Commute (D ρ) (series ρ g) := by
    intro y
    rw [D_apply,D_apply,map_div,(commute ρ g) y]
  let Z := (series ρ g)^[n+1] (s Y)
  have eq : D ρ (Z/Y)=1 := by
    rw [map_div,div_eq_one]
    dsimp only [Z]
    rw [Function.iterate_succ_apply,c.iterate_right n,move ρ s conj,←pre,stable]
  obtain ⟨a,e⟩ := h.generate _ eq
  have zero : χ T=1 := h.lift ▸ h.killed pos
  rw [←values ρ inv]
  change χ Z=χ Y
  apply div_eq_one.mp
  rw [←map_div,e,map_zpow,zero,one_zpow]

theorem vanish [Fact q.Prime] (fix : s T=T) (pos : 0 < k)
    (diff : (g:ZMod q)^(n+1) ≠ (g:ZMod q)^k)
    (σ : C →* C) (equiv : ∀ x, χ (s x)=σ (χ x)) {P Y : G}
    (stable : (series ρ g)^[n] (s P)=P) (pre : P=D ρ Y)
    (line : ∃ a : ℤ, χ Y=(χ W)^a) : χ Y=1 := by
  obtain ⟨a,ha⟩ := line
  have next := preimage ρ s conj h inv pos stable pre
  have localWeight := last ρ s conj h inv fix
  rw [equiv,ha,map_zpow] at next
  rw [equiv] at localWeight
  let t := σ (χ W)^a
  have up : t ^ (g^k:ℕ)=χ Y := by
    rw [ha,←localWeight]
    exact map_zpow (powMonoidHom (g^k:ℕ)) (σ (χ W)) a
  by_contra bad
  have nz : t≠1 := fun e => bad (by rw [←up,e,one_pow])
  have tor : t^q=1 := by
    change (σ (χ W)^a)^q=1
    rw [←map_zpow,←map_pow,←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast,
      ←h.order,pow_orderOf_eq_one,one_zpow,map_one]
  apply diff
  rw [←Nat.cast_pow,←Nat.cast_pow]
  exact VariableSplitMulti.eigen_eq tor nz (next.trans (ha.symm.trans up.symm))

end Resonance

/-- A weight w first encountered at n satisfies w+n=0 modulo q−1.
The exceptional case for a second division at depth k is w+k=1. -/
theorem distinct (hg : IsPrimitiveRoot (g:ZMod q) (q-1)) {w : ℕ}
    (depth : q-1 ∣ w+n) (test : (g:ZMod q)^(w+k)≠g) :
    (g:ZMod q)^(n+1) ≠ (g:ZMod q)^k := by
  intro e
  exact test (by rw [pow_add,←e,pow_succ,←mul_assoc,←pow_add,
    (hg.pow_eq_one_iff_dvd _).mpr depth,one_mul])

theorem example29 (n : ℕ) (depth : 28 ∣ 19+n) :
    (2:ZMod 29)^(n+1) ≠ (2:ZMod 29)^2 := by
  have e : (2:ZMod 29)^(19+n)=1 := by
    obtain ⟨a,ha⟩ := depth
    rw [ha,pow_mul,show (2:ZMod 29)^28=1 by decide,one_pow]
  intro h
  have bad : (2:ZMod 29)^(19+2)=2 := by
    rw [pow_add,←h,pow_succ _ n,←mul_assoc,←pow_add,e,one_mul]
  exact (by decide : (2:ZMod 29)^(19+2)≠2) bad

#print axioms localized
#print axioms preimage
#print axioms vanish
#print axioms distinct
#print axioms example29

end
end Proofs.Beal.VariableOrbitBadResonance
