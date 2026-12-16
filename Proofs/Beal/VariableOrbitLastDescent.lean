module

public import Proofs.Beal.VariableOrbitLineDescent
import Mathlib.Tactic

/-! # All tame weights, including a division immediately before the endpoint

An earlier interior division at weight one can occur only when the
root depth m exceeds one. No weight-one test is required at m=0. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLastDescent
open VariableOrbitAffineEnd
open VariableOrbitLineDescent (Terminal depth gap)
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
      ∃ (w : ℕ) (c : C) (a : ℕ), 1 ≤ w ∧ w ≤ q-1 ∧ lines w c ∧ σ c=c^(g^w:ℕ) ∧ x=c^a

variable {q g n m : ℕ}

/-- A true flag denotes the final division and a false flag denotes
all earlier occurrences of weight one. -/
def Needed (m : ℕ) (final : Bool) : Prop := if final then 0 < m else 1 < m

theorem phase (dep : q-1 ∣ 1+n) (lt : n < (q-1)*m) :
    ∃ final : Bool, Needed m final ∧ (if final then n+1=(q-1)*m else n+2 ≤ (q-1)*m) := by
  have pos : 0 < m := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at lt
    omega)
  by_cases last : n+1=(q-1)*m
  · exact ⟨true,pos,last⟩
  · have ge := Nat.le_of_dvd (show 0 < 1+n by omega) dep
    have many : 1 < m := by
      by_contra h
      have e : m=1 := by omega
      rw [e,mul_one] at lt last
      omega
    exact ⟨false,many,show n+2 ≤ (q-1)*m by omega⟩

variable [Fact q.Prime] (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (σ : C →* C) (adm : C → Prop) (loc : ∀ v, C →* H v) (t a : ∀ v, H v)
    (lines : ℕ → C → Prop)

variable {P : Type*} (D : P → P) (X : P) (χ : P → C) (m : ℕ)
    (tor : ∀ x : C, x^q=1)
    (good : ∀ Q, adm (χ Q)) (divide : ∀ Q, χ Q=1 → ∃ Y, D Y=Q)
    (weight : ∀ n Q, D^[n] Q=X → σ (χ Q)^(g^n:ℕ)=χ Q)
    (before : ∀ n Q, n < (q-1)*m → D^[n] Q=X → ∀ v, On (t v) (loc v (χ Q)))
    (last : ∀ Q, D^[(q-1)*m] Q=X → ∀ v, AtEnd m (t v) (a v) (loc v (χ Q)))
    (kernel : Kernel q g σ adm loc t lines) (stop : Terminal m σ adm loc t a)
    (second : ∀ w c, w≠1 → lines w c → ∀ n Q, (q-1) ∣ w+n → n+2 ≤ (q-1)*m →
      D^[n] Q=X → ∀ j : ℕ, χ Q=c^j → χ Q≠1 → False)

    (one : ∀ c, lines 1 c → ∀ (final : Bool), Needed m final →
      ∀ n Q, (q-1) ∣ 1+n → (if final then n+1=(q-1)*m else n+2 ≤ (q-1)*m) →
      D^[n] Q=X → ∀ j : ℕ, χ Q=c^j → χ Q≠1 → False)

include gen tor good divide weight before last kernel stop second one in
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
        by_cases first : w=1
        · subst w
          obtain ⟨final,need,atDepth⟩ := phase dep le
          exact one c line final need n Q dep atDepth eq j power nz
        · exact second w c first line n Q dep (gap (by omega) bound dep le) eq j power nz
      obtain ⟨Y,hy⟩ := divide Q zero
      exact ⟨Y,by rw [Function.iterate_succ_apply,hy,eq]⟩
  obtain ⟨Q,eq⟩ := reach _ le_rfl
  refine stop (χ Q) (good Q) ?_ (last Q eq)
  have mod : g^((q-1)*m) ≡ 1 [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,gen.pow_eq_one,one_pow]
  have wt := weight _ Q eq
  rwa [pow_eq_pow_of_modEq mod (tor _),pow_one] at wt

#print axioms phase
#print axioms excluded

end
end Proofs.Beal.VariableOrbitLastDescent
