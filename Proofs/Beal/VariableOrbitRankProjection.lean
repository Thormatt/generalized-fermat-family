module

public import Proofs.Beal.VariableOrbitRankLocal
public import Proofs.Beal.VariableOrbitRankImage
public import Proofs.Beal.VariableOrbitRankEndpoint
import Mathlib.Tactic

/-! # One projection of a simultaneous family of local roots

The source of each endpoint is a single global element. Local
divisibility is required at every place. Only the indicated projection
is used to read the independent tangents. When the target at w is the
power class group, take η to be proj (χ w (T w)) and z to be χ w (y w).
The kernel condition then follows from RankQuotient.ker.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankProjection
noncomputable section
open VariableOrbitRankDigit VariableOrbitRankQuotient
open VariableOrbitRankFiltration VariableCusp VariableCover
set_option maxHeartbeats 350000
set_option maxRecDepth 5500

variable {Ω G : Type*} [CommGroup G] {J : Ω → Type*} [∀ d, CommGroup (J d)]
    {q : ℕ} (loc : ∀ d, G →* J d)

section Product
variable {H : Ω → Type*} [∀ d, CommGroup (H d)] (χ : ∀ d, J d →* H d) (T : ∀ d, J d)

def localize : G →* ∀ d, ModOut (T d) :=
  MonoidHom.pi fun d => (proj (T d)).comp (loc d)

def read : (∀ d, ModOut (T d)) →* ∀ d, ModOut (χ d (T d)) :=
  MonoidHom.piMap (M:=fun d => ModOut (T d)) (N:=fun d => ModOut (χ d (T d)))
    (fun d => signed (J:=J d) (H:=H d) (χ d) (T d))

theorem power (inj : ∀ d, Function.Injective (fun y : ModOut (T d) => y^q)) :
    Function.Injective (fun y : ∀ d, ModOut (T d) => y^q) := by
  intro x y e
  exact funext fun d => inj d (congrFun e d)

theorem zero (glob : ∀ d x, χ d (loc d x) = 1) (x : G) :
    read χ T (localize loc T x) = 1 := by
  ext d
  change proj (χ d (T d)) (χ d (loc d x)) = 1
  rw [glob,map_one]

theorem ann (exp : ∀ d x, χ d x ^ q = 1) (y : ∀ d, ModOut (T d)) : read χ T y ^ q=1 := by
  exact funext fun d => VariableOrbitRankQuotient.ann (χ d) (T d)
    (exp d) (y d)

variable {m : ℕ}

theorem member {x : G} {y : ∀ d, J d} (eq : ∀ d, loc d x = (y d)^(q^m)) :
    (fun d => proj (χ d (T d)) (χ d (y d))) ∈ W q (localize loc T) (read χ T) m := by
  refine ⟨x,fun d => proj (T d) (y d),rfl,?_⟩
  ext d
  change proj (T d) (loc d x) = proj (T d) (y d) ^ (q^m)
  rw [eq,map_pow]

def atPlace (m : ℕ) (w : Ω) :
    W q (localize loc T) (read χ T) m →* ModOut (χ w (T w)) where
  toFun a := a.val w
  map_one' := rfl
  map_mul' _ _ := rfl

variable {k : Type*} [Field k] [Fact q.Prime] {K R L : Type*} [Field K] [CharP K q] [Algebra (ZMod q) K]
    [CommRing R] [Field L] [CharP L q] (w : Ω)
    {π : R →+* L} {ι : R →+* k} {i : K →+* L}
    {U : PowerClasses q k} (η : PowerClasses q k →* ModOut (χ w (T w)))
    {s : L} {s₀ B M : K} {I : Type*} [Fintype I] {v : I → K}
    (two : (2:L) ≠ 0) (ht : Reads q π ι U (2*s))
    (ker : ∀ z, η z=1 → ∃ n : ℤ, z=U^n)
    (det : ∀ b, Reads q π ι 1 b → b=0)
    (ns : s₀≠0) (nb : B≠0) (ind : LinearIndependent (ZMod q) v)
    (roots : ∀ j, ∃ (x : G) (y : ∀ d, J d) (z : PowerClasses q k) (b : L),
      (∀ d, loc d x = (y d)^(q^m)) ∧ η z = proj (χ w (T w)) (χ w (y w)) ∧ Reads q π ι z b ∧
      push q s b = 2*i (digit q s₀ B M (v j)))

include two ht ker det ns nb ind roots

theorem card [Finite (W q (localize loc T) (read χ T) m)] :
    q^Fintype.card I ≤ q * Nat.card (W q (localize loc T) (read χ T) m) := by
  apply VariableOrbitRankImage.card (atPlace (q:=q) loc χ T m w) two ht ker det ns nb M ind
  intro j
  obtain ⟨x,y,z,b,e,eq,r,u⟩ := roots j
  exact ⟨⟨_,member loc χ T e⟩,z,b,eq,r,u⟩

theorem lower {C : Type*} [CommGroup C] (red : G →* C)
    [Finite (F q (localize loc T) red 1)]
    (inj : ∀ d, Function.Injective (fun y : ModOut (T d) => y^q))
    (divide : ∀ x, red x=1 → ∃ z, x=z^q)
    (glob : ∀ d x, χ d (loc d x) = 1) (exp : ∀ d x, χ d x ^ q = 1) :
    q^Fintype.card I ≤ q * Nat.card (F q (localize loc T) red 1) := by
  let _ := VariableOrbitRankEndpoint.finite (localize loc T) red (read χ T) (power T inj)
    divide (zero loc χ T glob) (ann χ T exp) m
  exact (card loc χ T w η two ht ker det ns nb ind roots).trans (Nat.mul_le_mul_left _
    (VariableOrbitRankEndpoint.card (localize loc T) red (read χ T) (power T inj)
      divide (zero loc χ T glob) (ann χ T exp) m))

#print axioms power
#print axioms zero
#print axioms ann
#print axioms member
#print axioms card
#print axioms lower

end Product
end
end Proofs.Beal.VariableOrbitRankProjection
