import AWGNFourteenthAllGuardsFirstTwoRetainedState
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

def FourteenthLowFamilyLabelsSevenResidual.onePairTwoGuardIndices {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=2) (i : Fin B.q) :
    Fin 3→Fin (B.q+(B.b+f)) :=
  Fin.cases (Fin.castAdd (B.b+f) i) (fun d : Fin 2=>Fin.natAdd B.q (Fin.castAdd f (Fin.cast hb.symm d)))

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.all_guards_three_entry_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=2)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (B.q+(B.b+f))) (c : Fin 3→R),
      Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ a,∃ b,B.onePairTwoGuardIndices hb i b=I a) →
      let T := fun i : Fin (B.k j)=>v (B.A j i.succ)
      let U := fun i : Fin (B.k k)=>v (B.A k i.succ)
      let E := B.activatesAllProbes i
      let Q := joinVectors E (joinVectors T U)
      ∃ _L : LowAllGuardsInitialActivationSevenResidual B i j P y,
        (∀ u l,B.A k u≠B.activatesAllSites i l) ∧ CoordinateIndependent Q ∧
        (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
        (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) := by
  intro V g I c Ii Iz cp cz bas inc
  let Id := B.onePairTwoGuardIndices hb i
  obtain ⟨cov,w,wp,wz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨l,e⟩ := cov 0
    simpa only [e,Id,onePairTwoGuardIndices,Fin.cases_zero,g,Fin.addCases_left] using Iz l
  have col0 : V (Id 0)=(P.cov i).pk.val := by
    simp only [Id,onePairTwoGuardIndices,Fin.cases_zero,V,Fin.addCases_left]
  have col1 (d : Fin 2) : V (Id d.succ)=v (B.D (Fin.cast hb.symm d)) := by
    simp only [Id,onePairTwoGuardIndices,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
  let c0 (d : Fin B.b) := w (Fin.cast hb d).succ
  let r d := c0 d/w 0
  have rp d : 0<r d :=
    (dual_positive_quantities_nonzero _ _ (wp (Fin.cast hb d).succ) (wp 0)).2.2.2
  have eq : (P.cov i).pk.val=(fun j=> -(coordinates (fun d=>v (B.D d)) r j)) := by
    funext j
    have z := congrFun wz j
    change finSum (fun t=>w t*V (Id t) j)=0 at z
    rw [AwgnFieldProjection.finSum_succ] at z
    change w 0*V (Id 0) j+finSum (fun d : Fin 2=>w d.succ*V (Id d.succ) j)=0 at z
    rw [col0] at z
    have E : finSum (fun d : Fin 2=>w d.succ*V (Id d.succ) j)=coordinates (fun d=>v (B.D d)) c0 j := by
      simp only [col1,coordinates]
      have F : (fun d : Fin 2=>w d.succ*v (B.D (Fin.cast hb.symm d)) j)=
          (fun d : Fin 2=>c0 (Fin.cast hb.symm d)*v (B.D (Fin.cast hb.symm d)) j) := by
        funext d
        have e : Fin.cast hb (Fin.cast hb.symm d)=d := Fin.ext rfl
        simp only [c0,e]
      rw [F]
      exact finSum_cast_real hb.symm (fun d=>c0 d*v (B.D d) j)
    rw [E] at z
    have ne : w 0≠0 := by have p:=wp 0;grind only
    have scale : r=(fun d=>(1/w 0)*c0 d) := funext (fun d=>by dsimp [r];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have a := div_mul_cancel (a:=(1:R)) ne
    have z' := congrArg (fun x:R=>x*(1/w 0)) z
    grind only
  exact B.all_guards_first_two_retained_state i j k ij ik jk P iz r rp eq K0 sp y yl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
