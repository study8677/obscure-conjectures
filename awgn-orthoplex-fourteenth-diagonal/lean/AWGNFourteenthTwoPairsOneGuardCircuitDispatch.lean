import AWGNContainedFullCircuitReindex
import AWGNFourteenthRankThreeGuardTriangleWithSparePlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

def FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (d : Fin B.b) (i j : Fin B.q) : Fin 3→Fin (B.q+(B.b+f)) :=
  Fin.cases (Fin.castAdd (B.b+f) i) (Fin.cases (Fin.castAdd (B.b+f) j)
    (fun _ : Fin 1=>Fin.natAdd B.q (Fin.castAdd f d)))

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_pairs_one_guard_circuit_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (pp : ∀ i,B.k i=1)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let w : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
    let E := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
      (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
    ∀ (I : Fin 3→Fin (B.q+(B.b+f))) (c : Fin 3→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (∀ a,∃ b,B.twoPairsOneGuardIndices d i j b=I a) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
      ∃ act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M E,
        ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ PA : HistoricalCompactOn act P.W0 ω v σ,
          let V : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) PA.val
            (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D l)))
          let g : Fin 3→R := Fin.cases PA.weight (Fin.cases (P.cov k).pk.weight (fun _ : Fin 1=>(0:R)))
          ∃ a b : Fin 3,a≠b ∧ g a=0 ∧ g b=0 ∧ ∃ c : R,0<c ∧ (∀ u,V a u+c*V b u=0) ∧
          (∀ q,q≠a→q≠b→dot (V a) (V q)=0 ∧ dot (V b) (V q)=0) ∧
          (∀ q : Fin f,dot (V a) (y q)=0 ∧ dot (V b) (y q)=0) := by
  intro V w M E I c Ii Iz cp cz bas ort inc
  let Id := B.twoPairsOneGuardIndices d i j
  obtain ⟨cov,u,up,uz,ui⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have row0 : V (Id 0)=(P.cov i).pk.val := by simp only [Id,twoPairsOneGuardIndices,Fin.cases_zero,V,Fin.addCases_left]
  have row1 : V (Id 1)=(P.cov j).pk.val := by
    change V (Id ((0:Fin 2).succ))=(P.cov j).pk.val
    simp only [Id,twoPairsOneGuardIndices,Fin.cases_succ,Fin.cases_zero,V,Fin.addCases_left]
  have row2 : V (Id 2)=v (B.D d) := by
    change V (Id ((0:Fin 1).succ.succ))=v (B.D d)
    simp only [Id,twoPairsOneGuardIndices,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov 0
    simpa only [e,Id,twoPairsOneGuardIndices,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  have jz : (P.cov j).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov ((0:Fin 2).succ)
    simpa only [e,Id,twoPairsOneGuardIndices,Fin.cases_succ,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  have tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)) := by
    refine ⟨u 0,u 1,u 2,up 0,up 1,up 2,fun a=>?_⟩
    have q := congrFun uz a
    rw [awgn_coordinates_three,row0,row1,row2] at q
    exact q
  have ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))) := by
    have e : (fun a : Fin 2=>V (Id a.succ))=Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) := by
      funext a
      refine Fin.cases (motive:=fun a=>V (Id a.succ)=Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) a) row1 ?_ a
      intro k
      have z : k=0 := Fin.ext (by have q:=k.isLt;omega)
      subst k
      exact row2
    exact e ▸ ui
  have outside a : Id a≠Fin.natAdd B.q (Fin.castAdd f l) := by
    refine Fin.cases (motive:=fun a=>Id a≠Fin.natAdd B.q (Fin.castAdd f l)) ?_ ?_ a
    · intro z
      have q := congrArg Fin.val z
      change i.val=B.q+l.val at q
      have p:=i.isLt;omega
    · intro a
      refine Fin.cases (motive:=fun a=>Id a.succ≠Fin.natAdd B.q (Fin.castAdd f l)) ?_ ?_ a
      · intro z
        have q := congrArg Fin.val z
        change j.val=B.q+l.val at q
        have p:=j.isLt;omega
      · intro a z
        have q := congrArg Fin.val z
        change B.q+d.val=B.q+l.val at q
        exact dl (Fin.ext (by omega))
  have spare a : dot (V (Id a)) (v (B.D l))=0 := by
    obtain ⟨b,e⟩ := cov a
    have n u : I u≠Fin.natAdd B.q (Fin.castAdd f l) := by
      obtain ⟨v,h⟩ := inc u
      exact fun p=>outside v (h.trans p)
    simpa only [e,V,Fin.addCases_right,Fin.addCases_left] using ort _ n b
  exact B.rank_three_guard_triangle_one_retained_pair_and_guard P i j k ij ik jk (by rw [pp,pp,pp])
    d l dl iz jz tri ind (by simpa only [row1] using spare 1) (by simpa only [row2] using spare 2) K0 sp y yl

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
