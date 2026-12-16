module

public import Proofs.Beal.VariableOrbitAffineEnd
public import Proofs.Beal.VariableSplitMulti
import Mathlib.Tactic

/-! # Descent from an arithmetic kernel modulo torsion lines

The only classes tested in the kernel are tame eigenvectors satisfying
all the local line conditions. A single test at the terminal affine
coset handles fixed classes. The depth estimate works for any weights
between 2 and q−1 inclusive. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineDescent
open VariableOrbitAffineEnd
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {I C : Type*} [CommGroup C] {H : I → Type*} [∀ v, CommGroup (H v)]

/-- A projective description of nonzero eigenvectors in the line kernel.
No assumption about classes outside the kernel is used. -/
def Kernel (q g : ℕ) (σ : C →* C) (adm : C → Prop)
    (loc : ∀ v, C →* H v) (t : ∀ v, H v) (lines : ℕ → C → Prop) : Prop :=
  ∀ x, adm x → x≠1 → (∀ v, On (t v) (loc v x)) →
    ∀ n : ℕ, σ x ^ (g^n:ℕ)=x →
      ∃ (w : ℕ) (c : C) (a : ℕ), 2 ≤ w ∧ w ≤ q-1 ∧ lines w c ∧ σ c=c^(g^w:ℕ) ∧ x=c^a

/-- The endpoint requires a simultaneous affine test on the fixed classes. -/
def Terminal (m : ℕ) (σ : C →* C) (adm : C → Prop)
    (loc : ∀ v, C →* H v) (t a : ∀ v, H v) : Prop :=
  ∀ x, adm x → σ x=x → (∀ v, AtEnd m (t v) (a v) (loc v x)) → False

variable {q g n m w : ℕ}

theorem gap (pos : 2 ≤ w) (bound : w ≤ q-1) (depth : q-1 ∣ w+n)
    (lt : n < (q-1)*m) : n+2 ≤ (q-1)*m := by
  obtain ⟨a,ha⟩ := depth
  rcases le_or_gt a m with h|h
  · have z := Nat.mul_le_mul_left (q-1) h
    omega
  · have z := Nat.mul_le_mul_left (q-1) (show m+1 ≤ a from h)
    rw [Nat.mul_succ] at z
    omega

variable [Fact q.Prime] (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (σ : C →* C) (adm : C → Prop) (loc : ∀ v, C →* H v) (t a : ∀ v, H v)
    (lines : ℕ → C → Prop)

include gen in
theorem depth (x : C) (tor : x^q=1) (nz : x≠1)
    (low : σ x^(g^n:ℕ)=x) (high : σ x=x^(g^w:ℕ)) : q-1 ∣ w+n := by
  rw [high,←pow_mul] at low
  have eq := VariableSplitMulti.eigen_eq tor nz (low.trans (pow_one _).symm)
  rwa [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,←pow_add,Nat.cast_one,gen.pow_eq_one_iff_dvd] at eq

variable {P : Type*} (D : P → P) (X : P) (χ : P → C) (m : ℕ)
    (tor : ∀ x : C, x^q=1)
    (good : ∀ Q, adm (χ Q)) (divide : ∀ Q, χ Q=1 → ∃ Y, D Y=Q)
    (weight : ∀ n Q, D^[n] Q=X → σ (χ Q)^(g^n:ℕ)=χ Q)
    (before : ∀ n Q, n < (q-1)*m → D^[n] Q=X → ∀ v, On (t v) (loc v (χ Q)))
    (last : ∀ Q, D^[(q-1)*m] Q=X → ∀ v, AtEnd m (t v) (a v) (loc v (χ Q)))
    (kernel : Kernel q g σ adm loc t lines) (stop : Terminal m σ adm loc t a)
    (second : ∀ w c, lines w c → ∀ n Q, (q-1) ∣ w+n → n+2 ≤ (q-1)*m →
      D^[n] Q=X → ∀ j : ℕ, χ Q=c^j → χ Q≠1 → False)

include gen tor good divide weight before last kernel stop second in
theorem excluded : False := by
  have reach (n : ℕ) (le : n ≤ (q-1)*m) : ∃ Q, D^[n] Q=X := by
    induction n with
    | zero => exact ⟨X,rfl⟩
    | succ n ih =>
      obtain ⟨Q,eq⟩ := ih (by omega)
      have zero : χ Q=1 := by
        by_contra nz
        have wt := weight n Q eq
        obtain ⟨w,c,j,pos,bound,line,eig,power⟩ :=
          kernel (χ Q) (good Q) nz (before n Q le eq) n wt
        have dep := depth gen σ (χ Q) (tor _) nz wt (w:=w)
          (by rw [power,map_pow,eig,pow_right_comm])
        exact second w c line n Q dep (gap pos bound dep le) eq j power nz
      obtain ⟨Y,hy⟩ := divide Q zero
      exact ⟨Y,by rw [Function.iterate_succ_apply,hy,eq]⟩
  obtain ⟨Q,eq⟩ := reach _ le_rfl
  refine stop (χ Q) (good Q) ?_ (last Q eq)
  have mod : g^((q-1)*m) ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,gen.pow_eq_one,one_pow]
  have wt := weight _ Q eq
  rwa [pow_eq_pow_of_modEq mod (tor _),pow_one] at wt

#print axioms gap
#print axioms depth
#print axioms excluded

end
end Proofs.Beal.VariableOrbitLineDescent
