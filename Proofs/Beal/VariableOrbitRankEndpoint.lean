module

public import Proofs.Beal.VariableOrbitRankFiltration
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Choose

/-! # One kernel bounds the entire endpoint image

An endpoint at depth i+1 determines a coset modulo the readings at
depth i. Encode the coset and any deeper residue together by a residue
at depth i+1. Iterating gives an injection into the first layer without
a finite generation hypothesis on the ambient groups.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankEndpoint
open VariableOrbitRankFiltration

variable {q : ℕ} {G L C A : Type*} [CommGroup G] [CommGroup L] [CommGroup C] [CommGroup A]
    (loc : G →* L) (red : G →* C) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (loc x)=1)
    (ann : ∀ y, ψ y ^ q=1)

include inj ker ann

theorem pack (i : ℕ) :
    Nonempty ((W q loc ψ (i+1) × F q loc red (i+2)) ↪ (W q loc ψ i × F q loc red (i+1))) := by
  let V := W q loc ψ (i+1)
  let U := W q loc ψ i
  let π : V → A ⧸ U := fun w => (w.val : A ⧸ U)
  let r (w : V) : V := Function.invFun π (π w)
  have same (w : V) : π (r w) = π w :=
    Function.invFun_eq (f:=π) ⟨w,rfl⟩
  let diff (w : V) : U := ⟨w.val / (r w).val,QuotientGroup.eq_iff_div_mem.mp (same w).symm⟩
  have rep (w : V) : ∃ (x : G) (y : L), ψ y = w.val ∧ loc x = y^(q^(i+1)) := w.property
  choose x y hψ hloc using rep
  let enc (w : V) (z : F q loc red (i+2)) : F q loc red (i+1) :=
    ⟨red (x (r w)) * z.val,(F q loc red (i+1)).mul_mem
      ⟨_,_,rfl,hloc (r w)⟩ (down q loc red (i+1) z.property)⟩
  refine ⟨⟨fun z => (diff z.1,enc z.1 z.2),?_⟩⟩
  rintro ⟨w,z⟩ ⟨w',z'⟩ e
  have ev : w.val / (r w).val = w'.val / (r w').val :=
    congrArg (fun a : U × F q loc red (i+1) => a.1.val) e
  have ef : red (x (r w)) * z.val = red (x (r w')) * z'.val :=
    congrArg (fun a : U × F q loc red (i+1) => a.2.val) e
  have deep : red (x (r w)) / red (x (r w')) ∈ F q loc red (i+2) := by
    have eq : red (x (r w)) / red (x (r w')) = z'.val / z.val :=
      div_eq_div_iff_mul_eq_mul.mpr (ef.trans (mul_comm ..))
    rw [eq]
    exact (F q loc red (i+2)).div_mem z'.property z.property
  have sub := step inj ker ann (hloc (r w)) (hloc (r w')) deep
  rw [hψ,hψ] at sub
  have eq : π w = π w' := (same w).symm.trans
    ((QuotientGroup.eq_iff_div_mem.mpr sub).trans (same w'))
  have er : r w = r w' := congrArg (Function.invFun π) eq
  rw [er,div_eq_mul_inv,div_eq_mul_inv] at ev
  rw [er] at ef
  exact Prod.ext (Subtype.ext (mul_right_cancel ev)) (Subtype.ext (mul_left_cancel ef))

include zero

theorem telescope (m : ℕ) :
    Nonempty ((W q loc ψ m × F q loc red (m+1)) ↪ F q loc red 1) := by
  induction m with
  | zero =>
    refine ⟨⟨Prod.snd,?_⟩⟩
    intro x y h
    exact Prod.ext ((start q loc ψ zero x.1).trans (start q loc ψ zero y.1).symm) h
  | succ m ih =>
    obtain ⟨e⟩ := pack loc red ψ inj ker ann m
    exact ⟨e.trans ih.some⟩

theorem bound (m : ℕ) :
    Nonempty (W q loc ψ m ↪ F q loc red 1) := by
  have e : W q loc ψ m ↪ W q loc ψ m × F q loc red (m+1) :=
    ⟨fun w => (w,1),fun _ _ h => congrArg Prod.fst h⟩
  exact ⟨e.trans (telescope loc red ψ inj ker zero ann m).some⟩

theorem finite [Finite (F q loc red 1)] (m : ℕ) :
    Finite (W q loc ψ m) := by
  obtain ⟨e⟩ := bound loc red ψ inj ker zero ann m
  exact Finite.of_injective e e.injective

theorem card [Finite (F q loc red 1)] (m : ℕ) :
    Nat.card (W q loc ψ m) ≤ Nat.card (F q loc red 1) := by
  obtain ⟨e⟩ := bound loc red ψ inj ker zero ann m
  exact Nat.card_le_card_of_injective e e.injective

#print axioms pack
#print axioms telescope
#print axioms bound
#print axioms finite
#print axioms card

end Proofs.Beal.VariableOrbitRankEndpoint
