module

public import Proofs.Beal.VariableOrbitSweepConvolution
public import Proofs.Beal.VariableOrbitSweepRows
public import Proofs.Beal.VariableOrbitJacobiCheck
public import Proofs.Beal.VariableOrbitCompositeCertificate
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-! # Transport from a packed cyclic product to mixed Jacobi weights

Choose the order of the row as gⁱ and the order of its inverse as g⁻ⁱ.
For j=g⁻ᵏ, the inverse entry at ji is then the one at k−i.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepCyclic
open VariableOrbitCompositeProjection (row)
open VariableOrbitCompositeCertificate (Certificate)
open VariableOrbitSweepConvolution (digit test)
noncomputable section
set_option maxHeartbeats 1400000

variable {p q n t w : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero n]
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

variable {u : (ZMod p)ˣ} (size : n=p-1) (prim : IsPrimitiveRoot u n)

include size prim in
theorem bijective : Function.Bijective (fun i : ZMod n => u^i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun i j e => ZMod.val_injective n (prim.pow_inj i.val_lt j.val_lt e),
    by rw [ZMod.card,ZMod.card_units,size]⟩

include size prim in
theorem minus (po : Odd p) : u^(n/2)= -1 := by
  obtain ⟨k,hk⟩ := po
  have a : n/2+n/2=n := by omega
  have e : (u:P)^(n/2)*(u:P)^(n/2)=1 := by
    rw [←pow_add,a,←Units.val_pow_eq_pow_val,prim.pow_eq_one,Units.val_one]
  rw [←sq,show (1:P)=(1:P)^2 by simp,sq_eq_sq_iff_eq_or_eq_neg] at e
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
  apply e.resolve_left
  intro bad
  have eq : u^(n/2)=u^0 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,bad,pow_zero,Units.val_one]
  have z := NeZero.pos n
  have := prim.pow_inj (show n/2<n by omega) z eq
  omega

include size prim in
theorem certificate (ne : p≠q) (po : Odd p) {f : ℕ → ℕ}
    (matchRow : ∀ i, row ne t (u^i) ≡ f i [MOD q])
    (bound : ∀ i, f i ≤ q) (ok : test n q (n/2) f w) :
    ∃ L, Certificate ne t L := by
  let E := Equiv.ofBijective _ (bijective size prim)
  have val (i : ZMod n) : E i = u^i.val := rfl
  have add (i j : ZMod n) : E (i+j) = E i * E j := by
    rw [val,val,val,ZMod.val_add,←pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) prim.pow_eq_one
  let φ (i : ZMod n) := (E (-i) : P).val
  have inj : Function.Injective φ :=
    fun _ _ eq => neg_injective (E.injective (Units.ext (ZMod.val_injective p eq)))
  let L (i : ℕ) := digit q w (Function.invFun φ i).val
  have inv (i : ZMod n) : L (E i:P).val = digit q w (-i).val := by
    have eq := Function.leftInverse_invFun inj (-i)
    unfold φ at eq
    rw [neg_neg] at eq
    unfold L
    rw [eq]
  refine ⟨L,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := E.surjective j
  rw [←Equiv.sum_comp E]
  have z := VariableOrbitSweepConvolution.sound hq.out.pos
    (Nat.div_lt_self (NeZero.pos n) (by decide : 1<2)) bound ok (-k)
  have zero : E k = 1 ↔ -k=0 := by
    rw [neg_eq_zero,←E.injective.eq_iff (a:=k) (b:=0)]
    simp [val]
  have opp : E k = -1 ↔ -k = ((n/2:ℕ):ZMod n) := by
    have b : E ((n/2:ℕ):ZMod n) = -1 := by
      rw [val,ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos n) (by decide : 1<2)),
        minus size prim po]
    have twice : -((n/2:ℕ):ZMod n) = ((n/2:ℕ):ZMod n) := by
      obtain ⟨i,hi⟩ := po
      rw [neg_eq_iff_add_eq_zero,←Nat.cast_add,show n/2+n/2=n by omega,ZMod.natCast_self]
    rw [neg_eq_iff_eq_neg,twice,←b,E.injective.eq_iff]
  simp only [zero,opp,←add,inv,neg_add,sub_eq_add_neg] at z ⊢
  apply Nat.ModEq.trans _ z
  apply Nat.ModEq.add_right
  apply Nat.ModEq.sum
  intro i _
  exact (matchRow i.val).mul_right _

#print axioms minus
#print axioms certificate

end
end Proofs.Beal.VariableOrbitSweepCyclic

namespace Proofs.Beal.VariableOrbitSweepMixed
open VariableOrbitSweepConvolution (test)
open VariableOrbitSweepRows (entry)

/-- Direct order check for the primitive root mod p. -/
def period (p g : ℕ) : Bool :=
  g%p != 0 && g^(p-1)%p == 1 &&
    VariableOrbitJacobiCheck.all (fun i => g^i%p != 1) (p-2)

/-- A block beginning at weight 2*j. -/
def block (p q g : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | j,w::ws =>
    test (p-1) q ((p-1)/2) (entry p q g (q-1-2*j)) w && block p q g (j+1) ws

def check (p q g : ℕ) (ws : List ℕ) : Bool :=
  period p g && ws.length == (q-2)/2 && block p q g 1 ws

theorem join {p q g j : ℕ} {a b : List ℕ}
    (ha : block p q g j a) (hb : block p q g (j+a.length) b) :
    block p q g j (a++b) := by
  induction a generalizing j with
  | nil => simpa using hb
  | cons w ws ih =>
    rw [block,Bool.and_eq_true] at ha
    rw [List.cons_append,block,Bool.and_eq_true]
    refine ⟨ha.1,ih ha.2 ?_⟩
    rw [List.length_cons,show j+(ws.length+1)=j+1+ws.length by omega] at hb
    exact hb

theorem select {p q g j i : ℕ} {ws : List ℕ} (ok : block p q g j ws)
    (lo : j ≤ i) (hi : i < j + ws.length) :
    ∃ w, test (p-1) q ((p-1)/2) (entry p q g (q-1-2*i)) w := by
  induction ws generalizing j with
  | nil => simp at hi;omega
  | cons w ws ih =>
    rw [block,Bool.and_eq_true] at ok
    rw [List.length_cons] at hi
    obtain rfl|lt := lo.eq_or_lt
    · exact ⟨w,ok.1⟩
    exact ih ok.2 lt (by omega)

#print axioms join
#print axioms select

end Proofs.Beal.VariableOrbitSweepMixed
