import AWGNPositiveCircuitWeightView
import AWGNTwelfthTwoPairsThreeGuardCircuitSplit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 16000000 in
theorem two_head_guard_circuit_unconditional_weight_split {a b f n : Nat}
    (X : Fin 2→Fin n→R) (D : Fin b→Fin n→R) (Y : Fin f→Fin n→R)
    (gX : Fin 2→R) (DI : CoordinateIndependent D)
    (I : Fin (a+1)→Fin (2+(b+f))) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let V : Fin (2+(b+f))→Fin n→R := Fin.addCases X (Fin.addCases D Y)
    let g : Fin (2+(b+f))→R := Fin.addCases gX (Fin.addCases (fun _ : Fin b=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    let H := fun j : Fin 2=>Fin.castAdd (b+f) j
    let G := fun k : Fin b=>Fin.natAdd 2 (Fin.castAdd f k)
    let F := fun k : Fin f=>Fin.natAdd 2 (Fin.natAdd b k)
    let w := extendRegularWeight I c
    (∀ i,0≤w i) ∧ (∀ i,w (F i)=0) ∧ (∀ i,0<w (H i)→gX i=0) ∧
    (0<w (H 0) ∨ 0<w (H 1)) ∧
    (∀ j,w (H 0)*X 0 j+w (H 1)*X 1 j+coordinates D (fun k=>w (G k)) j=0) ∧
    (∀ j k,0<w j→w k=0→dot (V j) (V k)=0) ∧
    (∀ {e : Nat} (p : Fin e→Fin (2+(b+f))),Function.Injective p→(∀ i,0<w (p i))→
      ∀ j,0<w j→(∀ i,p i≠j)→CoordinateIndependent (fun i=>V (p i))) := by
  intro V g Iz cz bas ort H G F w
  obtain ⟨w0,wz,W,wo,wb⟩ := positive_circuit_weight_view V I Ii c cp cz bas ort
  have zF j : w (F j)=0 := by
    apply extend_regular_weight_at_inactive
    intro i h
    have e := Iz i
    rw [h] at e
    simp only [g,F,Fin.addCases_right] at e
    grind only
  have mx j (p : 0<w (H j)) : gX j=0 := by
    obtain ⟨k,h⟩ := (W _).1 p
    simpa only [h,g,H,Fin.addCases_left] using Iz k
  have mass p : w (H 0)*X 0 p+w (H 1)*X 1 p+coordinates D (fun k=>w (G k)) p=0 := by
    have h := congrFun wz p
    unfold coordinates at h
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=b+f),
      AwgnFieldProjection.finSum_partition (m:=b) (k:=f)] at h
    change finSum (fun i=>w (H i)*V (H i) p)+(finSum (fun i=>w (G i)*V (G i) p)+finSum (fun j=>w (F j)*V (F j) p))=0 at h
    simp only [V,H,G,Fin.addCases_left,Fin.addCases_right,zF,
      AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    exact h
  refine ⟨w0,zF,mx,?_,mass,wo,wb⟩
  apply Classical.byContradiction
  intro no
  have z i (np : ¬0<w (H i)) : w (H i)=0 := by have h:=w0 (H i);grind only
  have m j := mass j
  have q j : coordinates D (fun k=>w (G k)) j=0 := by
    simpa only [z 0 (fun h=>no (Or.inl h)),z 1 (fun h=>no (Or.inr h)),AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using m j
  have all j : w j=0 := by
    refine Fin.addCases (motive:=fun j=>w j=0) ?_ ?_ j
    · intro j
      exact Fin.cases (motive:=fun j=>w (H j)=0)
        (z 0 (fun h=>no (Or.inl h))) (fun k=>by
          have e : k.succ=(1:Fin 2) := congrArg Fin.succ (Subsingleton.elim k (0:Fin 1))
          rw [e];exact z 1 (fun h=>no (Or.inr h))) j
    · intro j
      exact Fin.addCases (motive:=fun j=>w (Fin.natAdd 2 j)=0)
        (DI _ q) zF j
  have p := (W (I 0)).2 ⟨0,rfl⟩
  change 0<w (I 0) at p
  rw [all] at p
  grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
