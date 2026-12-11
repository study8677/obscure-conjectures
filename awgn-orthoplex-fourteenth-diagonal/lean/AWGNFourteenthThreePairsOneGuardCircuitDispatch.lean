import AWGNContainedFullCircuitReindex
import AWGNFourteenthThreePairsOneGuardHistoryTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

def FourteenthLowFamilyLabelsSevenResidual.threePairsOneGuardIndices {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (g : Fin B.b) : Fin 4→Fin (B.q+(B.b+f)) :=
  Fin.addCases (motive:=fun _=>Fin (B.q+(B.b+f)))
    (fun i : Fin 3=>Fin.castAdd (B.b+f) (Fin.cast hq.symm i))
    (fun _ : Fin 1=>Fin.natAdd B.q (Fin.castAdd f g))

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_one_guard_circuit_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (ha : B.a=3) (pp : ∀ i,B.k i=1) (g l : Fin B.b) (lg : l≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let w : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (∀ i,∃ j,B.threePairsOneGuardIndices hq g j=I i) →
      OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro V w I c Ii Iz cp cz bas ort inc
  let Id := B.threePairsOneGuardIndices hq g
  obtain ⟨cov,u,up,uz,ui⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have pz i : (P.cov i).pk.weight=0 := by
    obtain ⟨j,e⟩ := cov (Fin.castAdd 1 (Fin.cast hq i))
    have x := Iz j
    rw [e] at x
    have eq : Fin.cast hq.symm (Fin.cast hq i)=i := Fin.ext rfl
    simpa only [Id,threePairsOneGuardIndices,Fin.addCases_left,eq,w] using x
  let H : Fin 4→Fin (n+7)→R := Fin.addCases (motive:=fun _=>Fin (n+7)→R)
    (fun i : Fin 3=>(P.cov (Fin.cast hq.symm i)).pk.val) (fun _ : Fin 1=>v (B.D g))
  have row k : V (Id k)=H k :=
    Fin.addCases (m:=3) (n:=1) (motive:=fun k=>V (Id k)=H k)
      (fun k=>by simp only [Id,threePairsOneGuardIndices,Fin.addCases_left,V,H])
      (fun k=>by simp only [Id,threePairsOneGuardIndices,Fin.addCases_right,Fin.addCases_left,V,H]) k
  have outsideGuard k : Id k≠Fin.natAdd B.q (Fin.castAdd f l) := by
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Id k≠Fin.natAdd B.q (Fin.castAdd f l)) ?_ ?_ k
    · intro i e
      simp only [Id,threePairsOneGuardIndices,Fin.addCases_left] at e
      have q := congrArg Fin.val e
      change i.val=B.q+l.val at q
      have p := i.isLt
      omega
    · intro i e
      simp only [Id,threePairsOneGuardIndices,Fin.addCases_right] at e
      have q := congrArg Fin.val e
      change B.q+g.val=B.q+l.val at q
      exact lg (Fin.ext (by omega))
  have outsideFinite (j : Fin f) k : Id k≠Fin.natAdd B.q (Fin.natAdd B.b j) := by
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Id k≠Fin.natAdd B.q (Fin.natAdd B.b j)) ?_ ?_ k
    · intro i e
      simp only [Id,threePairsOneGuardIndices,Fin.addCases_left] at e
      have q := congrArg Fin.val e
      change i.val=B.q+(B.b+j.val) at q
      have p := i.isLt
      omega
    · intro i e
      simp only [Id,threePairsOneGuardIndices,Fin.addCases_right] at e
      have q := congrArg Fin.val e
      change B.q+g.val=B.q+(B.b+j.val) at q
      have p := g.isLt
      omega
  have guard i : dot (H i) (v (B.D l))=0 := by
    obtain ⟨k,e⟩ := cov i
    have r j : I j≠Fin.natAdd B.q (Fin.castAdd f l) := by
      obtain ⟨a,e'⟩ := inc j
      exact fun n=>outsideGuard a (e'.trans n)
    have out := ort _ r k
    rw [e,row] at out
    simpa only [V,Fin.addCases_right,Fin.addCases_left] using out
  have finite i j : dot (H i) (y j)=0 := by
    obtain ⟨k,e⟩ := cov i
    have r a : I a≠Fin.natAdd B.q (Fin.natAdd B.b j) := by
      obtain ⟨b,e'⟩ := inc a
      exact fun n=>outsideFinite j b (e'.trans n)
    have out := ort _ r k
    rw [e,row] at out
    simpa only [V,Fin.addCases_right] using out
  exact B.three_pairs_one_guard_history_terminal hq ha pp g l lg P K0 sp y yl pz u up
    (by simpa only [row] using uz) (by simpa only [row] using ui) finite guard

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
