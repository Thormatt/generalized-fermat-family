module

public import Proofs.Beal.VariableOrbitLineDescent
public import Proofs.Beal.VariableOrbitLineBlock
public import Proofs.Beal.VariableSplitTameCriterion
import Mathlib.Tactic

/-! # The mixed-shift criterion modulo local character lines

Each tested projective line can use its own selection of places. The
affine endpoint and the line kernel use all places. No global absence
of weights or numerical nonresonance hypothesis is imposed. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineCriterion
open VariableCover VariableLocalization VariableSplitThirdChain VariableSplitStable
open VariableSplitTameCriterion VariableOrbitLineDescent VariableOrbitLineBlock
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] [Fact (Odd q)]
  {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [NumberField E] {d : k}
  [IsDedekindDomain (Cover q d)] [Fact (Irreducible (branchPoly d))]
  (r : k) (hr : IsPrimitiveRoot r q) (β : E) (hb : β^2=algebraMap k E d)
  (σ : E →+* E) (X : ClassGroup (Cover q d)) (m : ℕ)

variable (cop : (Module.finrank k E).Coprime q) (g : ℕ) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (s : k →+* k) (sd : s d=d) (sr : s r=r^g)
    (ext : σ.comp (algebraMap k E)=(algebraMap k E).comp s) (sb : σ β=β)
    (fixed : classMap q s sd X = X)
    {I : Type*} {K : I → Type*} [∀ v, Field (K v)] [∀ v, CharZero (K v)]
    (e b : ∀ v, K v) [∀ v, IsDedekindDomain (Cover q (e v))]
    (i : ∀ v, k →+* K v) (fe : ∀ v, i v d=e v) (f : ∀ v, E →+* K v)
    (sq : ∀ v, (f v).comp (algebraMap k E)=i v)
    (h : ∀ v, b v ^ 2=e v) (ne : ∀ v, b v≠0) (sign : ∀ v, f v β=b v)
    (u : ∀ v, K v →+* K v) (ub : ∀ v, u v (b v)=b v) (uf : ∀ v x, f v (σ x)=u v (f v x))

variable (A : ∀ v, ClassGroup (Cover q (e v)))
    (root : ∀ v, classMap q (i v) (fe v) X=A v^(q^m:ℕ))
    (ℓ : I → ℕ) (W : ∀ v, ClassGroup (Cover q (e v)))
    (lift : ∀ v, (D (rotateClass (d:=e v) (i v r)
      (hr.map_of_injective (i v).injective).pow_eq_one))^[ℓ v] (W v)=generator q (b v) (h v))
    (nz : ∀ v, VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)≠1)
    (nb : β≠0) (j : E →+* E) (ji : j.comp (algebraMap k E)=algebraMap k E)
    (jb : j β= -β)
    (lines : ℕ → PowerClasses q E → Prop)
    {P : ℕ → PowerClasses q E → Type*} (sel : ∀ w c, P w c → I)

local notation "a₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (A v)
local notation "t₀" => fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)
local notation "φ" => powerMap q σ
local notation "π" => fun v => powerMap q (f v)
local notation "χ" => signedCharacter q β hb
local notation "δ" => D (rotateClass (d:=d) r hr.pow_eq_one)
local notation "adm" => Admissible q β j

variable (kernel : Kernel (C:=PowerClasses q E) (H:=fun v => PowerClasses q (K v))
      q g (powerMap q σ) (Admissible q β j) (fun v => powerMap q (f v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v)) lines)
    (stop : Terminal (C:=PowerClasses q E) (H:=fun v => PowerClasses q (K v))
      m (powerMap q σ) (Admissible q β j) (fun v => powerMap q (f v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (W v))
      (fun v => VariableSplitSigned.signedCharacter q (h v) (ne v) (A v)))
    (blocked : ∀ w c, lines w c →
      Blocked q g w β (K:=fun z => K (sel w c z)) (fun z => i (sel w c z))
        (fun z => ℓ (sel w c z)) (fun z => VariableSplitSigned.signedCharacter q
          (h (sel w c z)) (ne (sel w c z)) (W (sel w c z))) c)

include hb nb cop gen sr ext sb fixed sq sign ub uf root lift nz ji jb kernel stop blocked in
theorem excluded : False := by
  let _ := cover_dedekind q (show algebraMap k E d ≠ 0 by rw [←hb];exact pow_ne_zero _ nb)
  have good (Q : ClassGroup (Cover q d)) : adm (χ Q) := by
    refine ⟨?_,inverted β hb nb j ji jb Q⟩
    rw [←base β hb nb]
    exact VariableSplitGoodPrime.representative hb nb _
  have compat (v : I) (x : k) : i v (s x)=u v (i v x) := by
    have a (y : k) : f v (algebraMap k E y)=i v y := DFunLike.congr_fun (sq v) y
    have b : σ (algebraMap k E x)=algebraMap k E (s x) := DFunLike.congr_fun ext x
    rw [←a,←b,uf,a]
  refine VariableOrbitLineDescent.excluded (C:=PowerClasses q E)
    (H:=fun v => PowerClasses q (K v)) gen φ adm π t₀ a₀ lines δ X χ m
    VariableKernel.classes_exponent good (VariableKernel.divide r hr β hb cop) ?_ ?_ ?_
    kernel stop ?_
  · intro n Q eq
    exact VariableSplitTameWeight.weight r hr β hb g s sd sr σ ext sb n Q (by rw [eq,fixed])
  · intro n Q lt eq v
    rw [←VariableSplitLocalization.signed_character_map q (i v) (fe v) (f v) (sq v)
      β hb (h v) (ne v) (sign v)]
    let hi := hr.map_of_injective (i v).injective
    apply VariableOrbitAffineEnd.before (i v r) hi (h v) (ne v) (W v) (lift v) (nz v)
      _ (A v) lt
    rw [←VariableSplitTameDouble.transport (i v r) hi (i v) (fe v) hr rfl,eq,root]
  · intro Q eq v
    rw [←VariableSplitLocalization.signed_character_map q (i v) (fe v) (f v) (sq v)
      β hb (h v) (ne v) (sign v)]
    let hi := hr.map_of_injective (i v).injective
    apply VariableOrbitAffineEnd.endpoint (i v r) hi (h v) (ne v) (W v) (lift v) (nz v)
    rw [←VariableSplitTameDouble.transport (i v r) hi (i v) (fe v) hr rfl,eq,root]
  · intro w c line n Q dep gap eq j power nonzero
    let p := sel w c
    apply VariableOrbitLineBlock.block (K:=fun z => K (p z)) (e:=fun z => e (p z))
      (b:=fun z => b (p z)) hb nb r hr (fun z => i (p z)) (fun z => fe (p z))
      (fun z => h (p z)) (fun z => ne (p z)) (blocked w c line) Q j power nonzero
    intro z
    let v := p z
    exact VariableOrbitLinePreimage.ready r hr (i v) (fe v) (h v) (ne v) gen s sd sr
      (u v) (ub v) (compat v) (W v) (lift v) (nz v) Q (A v) dep gap
      (by rw [eq,fixed]) (by rw [eq,root])

#print axioms excluded

end
end Proofs.Beal.VariableOrbitLineCriterion
