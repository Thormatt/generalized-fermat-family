module

public import Proofs.Beal.VariableOrbitOddMomentFinite
import Mathlib.Tactic

/-! # Uniform initial slope test at the right prime 7 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSeven
open VariableOrbitOddMomentSpecial VariableOrbitOddMomentFinite VariableOrbitOddMomentPeriod
open VariableOrbitOddMomentCarry (span)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

scoped instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩

def codes5 : ℕ → ℕ → ℕ × ℕ
  | 2, 4 => (2, 514)
  | 3, 3 => (2, 514)
  | 4, 6 => (2, 514)
  | 5, 2 => (2, 514)
  | _, _ => (0, 0)

theorem checked5 : batch 7 588 5 codes5 = true := by decide +kernel

def codes11 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (2, 514)
  | 2, 1 => (2, 514)
  | 2, 2 => (2, 514)
  | 2, 3 => (2, 514)
  | 2, 4 => (2, 514)
  | 2, 5 => (4, 67372036)
  | 2, 6 => (2, 514)
  | 3, 2 => (2, 514)
  | 4, 0 => (2, 514)
  | 4, 1 => (2, 514)
  | 4, 2 => (2, 514)
  | 4, 3 => (2, 514)
  | 4, 4 => (4, 67372036)
  | 4, 5 => (2, 514)
  | 4, 6 => (2, 514)
  | 5, 6 => (2, 514)
  | _, _ => (0, 0)

theorem checked11 : batch 7 588 11 codes11 = true := by decide +kernel

def codes13 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (14, 142533647683450528149317003251207)
  | 3, 0 => (7, 1978051600582407)
  | 4, 0 => (14, 142533647683450528149317003251207)
  | 5, 0 => (7, 1978051600582407)
  | _, _ => (0, 0)

theorem checked13 : batch 7 588 13 codes13 = true := by decide +kernel

def codes17 : ℕ → ℕ → ℕ × ℕ
  | 2, 1 => (2, 514)
  | 3, 6 => (2, 514)
  | 4, 5 => (2, 514)
  | 5, 4 => (2, 514)
  | _, _ => (0, 0)

theorem checked17 : batch 7 588 17 codes17 = true := by decide +kernel

def codes19 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (2, 514)
  | 4, 0 => (2, 514)
  | _, _ => (0, 0)

theorem checked19 : batch 7 588 19 codes19 = true := by decide +kernel

def codes23 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (2, 514)
  | 2, 1 => (4, 67372036)
  | 2, 2 => (2, 514)
  | 2, 3 => (2, 514)
  | 2, 4 => (2, 514)
  | 2, 5 => (2, 514)
  | 2, 6 => (2, 514)
  | 3, 6 => (2, 514)
  | 4, 0 => (2, 514)
  | 4, 1 => (2, 514)
  | 4, 2 => (2, 514)
  | 4, 3 => (2, 514)
  | 4, 4 => (2, 514)
  | 4, 5 => (4, 67372036)
  | 4, 6 => (2, 514)
  | 5, 4 => (2, 514)
  | _, _ => (0, 0)

theorem checked23 : batch 7 588 23 codes23 = true := by decide +kernel

def codes25 : ℕ → ℕ → ℕ × ℕ
  | 2, 3 => (2, 514)
  | 3, 2 => (2, 514)
  | 4, 1 => (2, 514)
  | 5, 6 => (2, 514)
  | _, _ => (0, 0)

theorem checked25 : batch 7 588 25 codes25 = true := by decide +kernel

def codes31 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (2, 514)
  | 4, 0 => (2, 514)
  | _, _ => (0, 0)

theorem checked31 : batch 7 588 31 codes31 = true := by decide +kernel

def codes37 : ℕ → ℕ → ℕ × ℕ
  | 2, 5 => (2, 514)
  | 3, 1 => (2, 514)
  | 4, 4 => (2, 514)
  | 5, 3 => (2, 514)
  | _, _ => (0, 0)

theorem checked37 : batch 7 588 37 codes37 = true := by decide +kernel

def codes41 : ℕ → ℕ → ℕ × ℕ
  | 2, 0 => (196, 30991069734155753888503758901778753529837370074441887214282314616105267866132538358854709360957741652608873055288213133712221657551607378878203976980879294835868162981689179968296473232078833187696300202675337672801866511642803605385452897344552103973998825008170575033058189372887896200750088648260163329521757071560346361760210125615327142903709821027432971367087150084094279181799748254473642862188052545888120058579581963913149492645951239963174592847444025017446705)
  | 3, 0 => (196, 662094002678808884616995396637012238522978514060657401880735224614397990571308043334877601477485187032430962978345703166828553860430035916257883270062697878510578060518334153789082721997123009340104988676910179973222887311543676451934075421962887521384497537933286604886794176761564970483989919787619706041816282773852273736032235822375235071993312646482366449864205348494712968827769353234792410052330853377152654452113544466540539926493156205518752473938472714159108)
  | 4, 0 => (196, 30991069734155753888503758901778753529837370074441887214282314616105267866132538358854709360957741652608873055288213133712221657551607378878203976980879294835868162981689179968296473232078833187696300202675337672801866511642803605385452897344552103973998825008170575033058189372887896200750088648260163329521757071560346361760210125615327142903709821027432971367087150084094279181799748254473642862188052545888120058579581963913149492645951239963174592847444025017446705)
  | 5, 0 => (196, 662094002678808884616995396637012238522978514060657401880735224614397990571308043334877601477485187032430962978345703166828553860430035916257883270062697878510578060518334153789082721997123009340104988676910179973222887311543676451934075421962887521384497537933286604886794176761564970483989919787619706041816282773852273736032235822375235071993312646482366449864205348494712968827769353234792410052330853377152654452113544466540539926493156205518752473938472714159108)
  | _, _ => (0, 0)

theorem checked41 : batch 7 588 41 codes41 = true := by decide +kernel

theorem test {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Field R] [Algebra (ZMod 7) R]
    {w : R} (hw : IsPrimitiveRoot w p) (lt : 7<p) (ne : p%7≠1) (ok : (p+1)%49≠0)
    (l d : ZMod 7) : Target R p l d := by
  have u := subcase (p:=p) (q:=7) 2 (by omega) (by decide) (by decide)
  have v := subcase (p:=p) (q:=7) 3 (by omega) (by decide) (by decide)
  have h := subcase (p:=p) (q:=7) 7 lt (by decide) (by decide)
  have g : p%span 7%7≠1 := by rw [span,Nat.mod_mul_right_mod]; exact ne
  have step (a : ℕ) (ha : a.Prime) (small : a<p) : a.Coprime p :=
    (Nat.coprime_primes ha hp.out).mpr small.ne
  have cp : Nat.Coprime 588 p := by
    rw [show 588 = 2^2 * 3 * 7^2 by decide]
    exact (((step 2 (by decide) (by omega)).pow_left 2).mul_left
      (step 3 (by decide) (by omega))).mul_left ((step 7 (by decide) lt).pow_left 2)
  have cases : p%span 7=5 ∨ p%span 7=11 ∨ p%span 7=13 ∨ p%span 7=17 ∨ p%span 7=19 ∨ p%span 7=23 ∨ p%span 7=25 ∨ p%span 7=31 ∨ p%span 7=37 ∨ p%span 7=41 := by
    have lim : p % span 7 < 42 := Nat.mod_lt _ (by decide)
    generalize p % span 7 = a at u v h g lim ⊢
    interval_cases a <;> norm_num at *
  rcases cases with r5|r11|r13|r17|r19|r23|r25|r31|r37|r41
  · exact target lt (by decide) ok cp hw ne (c:=codes5) (by rw [r5]; exact checked5) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes11) (by rw [r11]; exact checked11) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes13) (by rw [r13]; exact checked13) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes17) (by rw [r17]; exact checked17) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes19) (by rw [r19]; exact checked19) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes23) (by rw [r23]; exact checked23) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes25) (by rw [r25]; exact checked25) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes31) (by rw [r31]; exact checked31) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes37) (by rw [r37]; exact checked37) l d
  · exact target lt (by decide) ok cp hw ne (c:=codes41) (by rw [r41]; exact checked41) l d

#print axioms test

end Proofs.Beal.VariableOrbitOddMomentSeven
