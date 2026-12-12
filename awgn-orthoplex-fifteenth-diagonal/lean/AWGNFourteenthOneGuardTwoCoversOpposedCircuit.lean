import AWGNFourteenthOneGuardTwoCoversOpposed
import AWGNContainedFullCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_secondary_two_covers_opposed_circuit {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a))) :
    let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases
      (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
      (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
    let g : Fin (3+(1+f))→R := Fin.addCases
      (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
      (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 2→Fin (3+(1+f))) (c : Fin 2→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∀ a,∃ b : Fin 2,Fin.cases (Fin.castAdd (1+f) (1:Fin 3))
        (fun _ : Fin 1=>Fin.castAdd (1+f) (2:Fin 3)) b=I a) →
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro V g I c Ii Iz cp cz ci out inc T U E Q _ _ _ _ qk qg
  let Id : Fin 2→Fin (3+(1+f)) := Fin.cases (Fin.castAdd (1+f) (1:Fin 3))
    (fun _ : Fin 1=>Fin.castAdd (1+f) (2:Fin 3))
  obtain ⟨cov,b,bp,bz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have iz1 : (P.cov j).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    have h := Iz a
    rw [he] at h
    simp only [Id,g,Fin.addCases_left,Fin.cases_zero] at h
    exact h
  have iz2 : (P.cov k).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 1
    have h := Iz a
    rw [he] at h
    change g (Id ((0:Fin 1).succ))=0 at h
    simp only [Id,g,Fin.addCases_left,Fin.cases_succ] at h
    exact h
  have e0 : V (Id 0)=(P.cov j).pk.val := rfl
  have e1 : V (Id 1)=(P.cov k).pk.val := rfl
  have pair : PositivePairCancellation (P.cov j).pk.val (P.cov k).pk.val := by
    refine ⟨b 0,b 1,bp 0,bp 1,?_⟩
    intro a
    have p := congrFun bz a
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at p
    change b 0*V (Id 0) a+b 1*V (Id 1) a=0 at p
    rwa [e0,e1] at p
  obtain ⟨u,up,opp2⟩ := positive_pair_ratio pair
  let guard := Fin.natAdd 3 (Fin.castAdd f (0:Fin 1))
  have noG a : I a≠guard := by
    obtain ⟨b,he⟩ := inc a
    intro e
    have cc := congrArg (fun a : Fin (3+(1+f))=>a.val) (he.trans e)
    have hh : b=0 ∨ b=1 := (by decide : ∀ b : Fin 2,b=0 ∨ b=1) b
    rcases hh with rfl|rfl
    · change 1=3 at cc;omega
    · change 2=3 at cc;omega
  have polar : dot (P.cov k).pk.val (v (B.D l))=0 := by
    obtain ⟨z,he⟩ := cov 1
    simpa only [he,e1,guard,V,Fin.addCases_right,Fin.addCases_left] using out guard noG z
  exact B.one_guard_two_covers_opposed i j k ij ik jk d l dl P K0 sp y yl rank hj hk L kd σ ss X iz r rp opp
    iz1 iz2 u up opp2 polar
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a))
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qg (Fin.castAdd (B.k j+B.k k) a))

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
