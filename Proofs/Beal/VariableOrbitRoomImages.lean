module

public import Proofs.Beal.VariableOrbitRoom
import Mathlib.Tactic

/-! # Independent local images reduce the space of unramified radicals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomImages
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500


open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableClassAction (action)
open VariableAwayFields (j xi_primitive)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankSplit (plus minus dual)
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRankVirtual (signed)
open VariableOrbitRankCyclotomic (mixed)
open VariableOrbitRankAudit (count transfer)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRoom (Small radical)
open scoped Classical IsMulCommutative

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
local notation "θ" => j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))

/-- All virtual classes with the two specified signs, before testing localization. -/
def space : Subgroup (PowerClasses q E) where
  carrier := {x | x ∈ signed q θ ∧ τ₀ x=x}
  one_mem' := ⟨(signed q θ).one_mem,map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨(signed q θ).mul_mem hx hy,by rw [map_mul,fx,fy]⟩
  inv_mem' := by
    rintro x ⟨hx,fx⟩
    exact ⟨(signed q θ).inv_mem hx,by rw [map_inv,fx]⟩

theorem mem (c : PowerClasses q E) :
    c ∈ space E h ↔ VariableOrbitProjectZero.Virtual q c ∧
      powerMap q (θ).toRingHom c=c⁻¹ ∧ τ₀ c=c :=
  and_assoc

/-- Two global classes whose local images remain independent after extending residues. -/
def Images : Prop :=
  ∃ a b : PowerClasses q E, a ∈ space E h ∧ b ∈ space E h ∧
    ∀ {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
      [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p),
      orderOf (q:ZMod p) = Module.finrank (ZMod q) K →
      ∀ i : K →+* M, Function.Injective
        (fun u : Fin q × Fin q => localMap E h hw i (a^u.1.val * b^u.2.val))

variable (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) (i : K →+* M)
local notation "B" => group E h hw i
local notation "P" => plus (U:=PowerClasses q E) τ₀ B
local notation "N" => minus (U:=PowerClasses q E) τ₀ B

private theorem cancel {G H : Type*} [CommGroup G] [CommGroup H]
    {I : Type*} (f : G →* H) (v : I → G)
    (inj : Function.Injective (fun x => f (v x))) {x y : I} {c d : G}
    (eq : v x * c = v y * d) (cx : f c = 1) (dy : f d = 1) : x = y ∧ c = d := by
  have loc := congrArg f eq
  rw [map_mul,map_mul,cx,dy] at loc
  have same : x=y := inj (mul_right_cancel loc)
  subst y
  exact ⟨rfl,mul_left_cancel eq⟩

omit [Algebra (ZMod q) K] in
/-- Distinct local images give disjoint translates of the locally trivial subgroup. -/
theorem translate {I : Type*} (v : I → PowerClasses q E) (ok : ∀ x, v x ∈ space E h)
    (inj : Function.Injective (fun x => localMap E h hw i (v x))) :
    Nonempty ((I × P) ↪ space E h) := by
  let tr (x : I × P) : space E h :=
    ⟨v x.1*x.2.val,(space E h).mul_mem (ok x.1) ⟨x.2.property.1.1,x.2.property.2⟩⟩
  refine ⟨⟨tr,?_⟩⟩
  rintro ⟨x,c⟩ ⟨y,d⟩ e
  have eq : v x*c.val=v y*d.val := congrArg Subtype.val e
  have cx : localMap E h hw i c.val = 1 := c.property.1.2
  have dy : localMap E h hw i d.val = 1 := d.property.1.2
  obtain ⟨same,id⟩ := cancel (G:=PowerClasses q E)
    (H:=(ZMod p)ˣ → PowerClasses q (T q M)) (localMap E h hw i) v inj eq cx dy
  exact Prod.ext same (Subtype.ext id)

variable [ho : Fact (Odd q)]
include ord

theorem bound (laws : Laws) {I : Type*} (v : I → PowerClasses q E)
    (ok : ∀ x, v x ∈ space E h)
    (inj : Function.Injective (fun x => localMap E h hw i (v x))) :
    Finite (radical E h hw i) ∧
      Nat.card I * Nat.card (radical E h hw i) ≤ (count E h)^2 := by
  obtain ⟨t⟩ := translate E h hw i v ok inj
  have emb : Nonempty (space E h ↪ mixed E h) :=
    VariableOrbitRankDirect.embed E h _ (fun c hc => (mem E h c).mp hc)
  obtain ⟨a⟩ := emb
  have upper : Nat.card I * Nat.card P ≤ count E h := by
    rw [← Nat.card_prod]
    exact (Nat.card_le_card_of_injective (t.trans a) (t.trans a).injective).trans
      (transfer E h)
  obtain ⟨f⟩ := VariableOrbitRankRadical.reflected E h hw i laws.detect laws.artin ord
  have card : Nat.card (rootsOfUnity q E)=q := (xi_primitive E h).card_rootsOfUnity
  have := Nat.finite_of_card_ne_zero (card.symm ▸ hq.out.ne_zero : Nat.card (rootsOfUnity q E) ≠ 0)
  have := VariableOrbitRankDual.finiteHom (ClassGroup (𝓞 E)) (rootsOfUnity q E)
  obtain ⟨it,is,comm⟩ := VariableOrbitRankInvolutions.classes E h
  have lower : Nat.card N ≤ count E h :=
    (Nat.card_le_card_of_injective f f.injective).trans
      ((VariableOrbitRankDual.bound ho.out card (action E θ) (action E (τ E h))
        it is comm).trans (transfer E h))
  obtain ⟨g⟩ := VariableOrbitRankCyclotomic.ordinary E h hw i
  let _ := Finite.of_injective g g.injective
  let _ := Finite.of_injective f f.injective
  obtain ⟨e⟩ := VariableOrbitRankSplit.embed (U:=PowerClasses q E) τ₀ B
    ho.out VariableKernel.classes_exponent (VariableOrbitRankInvolutions.powers E h).2.1
  refine ⟨Finite.of_injective e e.injective,
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective e e.injective)).trans ?_⟩
  rw [Nat.card_prod,← Nat.mul_assoc,sq]
  exact Nat.mul_le_mul upper lower

omit ord in
theorem small (laws : Laws) (rank : count E h ≤ q^2) (witness : Images E h) : Small E h := by
  obtain ⟨a,b,ha,hb,ind⟩ := witness
  intro K M _ _ _ _ _ _ _ w hw ord i
  obtain ⟨fin,le⟩ := bound E h hw ord i laws (fun u : Fin q × Fin q => a^u.1.val*b^u.2.val)
    (fun u => (space E h).mul_mem ((space E h).pow_mem ha _) ((space E h).pow_mem hb _))
    (ind hw ord i)
  rw [Nat.card_prod,Nat.card_fin,←sq] at le
  have cap : Nat.card (radical E h hw i) ≤ q^2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hq.out.pos 2)
    rw [←sq]
    exact le.trans (Nat.pow_le_pow_left rank 2)
  exact ⟨fin,lt_of_le_of_lt cap (pow_lt_pow_right₀ hq.out.one_lt (by decide))⟩


#print axioms translate
#print axioms bound
#print axioms small

end
end Proofs.Beal.VariableOrbitRoomImages
