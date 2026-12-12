import AWGNFourteenthHeightNineTwoCoversTwoSelectedGuardsWithRetainedTerminal
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

def FourteenthLowFamilyLabelsSevenResidual.twoCoversSelectedGuardsIndices {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (G : Fin 2→Fin B.b) :
      Fin 4→Fin (B.q+(B.b+f)) :=
  Fin.cases (Fin.castAdd (B.b+f) i) (Fin.cases (Fin.castAdd (B.b+f) j)
    (fun d=>Fin.natAdd B.q (Fin.castAdd f (G d))))

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_two_covers_selected_guard_tetrahedron_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : B.k i+B.k j+B.k k=3)
    (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (d : Fin B.b) (out : ∀ a,G a≠d)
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
      (∀ a,∃ b,B.twoCoversSelectedGuardsIndices i j G b=I a) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
      Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro V w I c Ii Iz cp cz bas ort inc
  let Id := B.twoCoversSelectedGuardsIndices i j G
  let M z := (P.cov z).pk.val
  obtain ⟨cov,u,up,uz,ui⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have row0 : V (Id 0)=M i := by simp only [Id,twoCoversSelectedGuardsIndices,Fin.cases_zero,V,Fin.addCases_left,M]
  have row1 : V (Id 1)=M j := by
    change V (Id ((0:Fin 3).succ))=M j
    simp only [Id,twoCoversSelectedGuardsIndices,Fin.cases_succ,Fin.cases_zero,V,Fin.addCases_left,M]
  have rowG (d : Fin 2) : V (Id d.succ.succ)=v (B.D (G d)) := by
    simp only [Id,twoCoversSelectedGuardsIndices,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov 0
    simpa only [e,Id,twoCoversSelectedGuardsIndices,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  have jz : (P.cov j).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov ((0:Fin 3).succ)
    simpa only [e,Id,twoCoversSelectedGuardsIndices,Fin.cases_succ,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  let gc (d : Fin 2) := u d.succ.succ
  let r := u 1/u 0
  let sG d := gc d/u 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (up 1) (up 0)).2.2.2
  have spG d : 0<sG d := (dual_positive_quantities_nonzero _ _ (up d.succ.succ) (up 0)).2.2.2
  have rel a : M i a+r*M j a+coordinates (fun d=>v (B.D (G d))) sG a=0 := by
    have z := congrFun uz a
    change finSum (fun t=>u t*V (Id t) a)=0 at z
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ] at z
    change u 0*V (Id 0) a+(u 1*V (Id 1) a+
      finSum (fun d : Fin 2=>u d.succ.succ*V (Id d.succ.succ) a))=0 at z
    simp only [row0,row1,rowG] at z
    have cz : u 0*M i a+(u 1*M j a+coordinates (fun d=>v (B.D (G d))) gc a)=0 := z
    have nz : u 0≠0 := by have p:=up 0;grind only
    have scale : sG=(fun d=>(1/u 0)*gc d) := funext (fun d=>by dsimp [sG];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have id := div_mul_cancel (a:=(1:R)) nz
    have rr := div_mul_cancel (a:=u 1) nz
    change r*u 0=u 1 at rr
    have l := congrArg (fun x:R=>x*(1/u 0)) cz
    grind only
  have VI : CoordinateIndependent (Fin.cases (M j) (fun d=>v (B.D (G d)))) := by
    have E : (fun d : Fin 3=>V (Id d.succ))=Fin.cases (M j) (fun d=>v (B.D (G d))) := by
      funext d
      exact Fin.cases (motive:=fun d=>V (Id d.succ)=Fin.cases (M j) (fun d=>v (B.D (G d))) d) row1 rowG d
    exact E ▸ ui
  have finiteOut (f' : Fin f) a : Id a≠Fin.natAdd B.q (Fin.natAdd B.b f') := by
    refine Fin.cases (motive:=fun a=>Id a≠Fin.natAdd B.q (Fin.natAdd B.b f')) ?_ ?_ a
    · intro e
      have q := congrArg Fin.val e
      change i.val=B.q+(B.b+f'.val) at q
      have p:=i.isLt;omega
    · intro a
      refine Fin.cases (motive:=fun a=>Id a.succ≠Fin.natAdd B.q (Fin.natAdd B.b f')) ?_ ?_ a
      · intro e
        have q := congrArg Fin.val e
        change j.val=B.q+(B.b+f'.val) at q
        have p:=j.isLt;omega
      · intro d e
        have q := congrArg Fin.val e
        change B.q+(G d).val=B.q+(B.b+f'.val) at q
        have p:=(G d).isLt;omega
  have keepOut k (ik : i≠k) (jk : j≠k) a : Id a≠Fin.castAdd (B.b+f) k := by
    refine Fin.cases (motive:=fun a=>Id a≠Fin.castAdd (B.b+f) k) ?_ ?_ a
    · exact fun e=>ik (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) e))
    · intro a
      refine Fin.cases (motive:=fun a=>Id a.succ≠Fin.castAdd (B.b+f) k) ?_ ?_ a
      · exact fun e=>jk (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) e))
      · intro d e
        have p := k.isLt
        have q := congrArg Fin.val e
        change B.q+(G d).val=k.val at q
        omega
  have ext t (hx : ∀ a,Id a≠t) a : dot (V (Id a)) (V t)=0 := by
    obtain ⟨b,e⟩ := cov a
    have outside j : I j≠t := by
      obtain ⟨k,e'⟩ := inc j
      exact fun p=>hx k (e'.trans p)
    simpa only [e] using ort t outside b
  have eY a j : dot (V (Id a)) (y j)=0 := by
    simpa only [V,Fin.addCases_right] using ext _ (finiteOut j) a
  have eK k (ik : i≠k) (jk : j≠k) a : dot (V (Id a)) (M k)=0 := by
    simpa only [V,M,Fin.addCases_left] using ext _ (keepOut k ik jk) a
  have rawOut a : Id a≠Fin.natAdd B.q (Fin.castAdd f d) := by
    refine Fin.cases (motive:=fun a=>Id a≠Fin.natAdd B.q (Fin.castAdd f d)) ?_ ?_ a
    · intro e
      have p := i.isLt
      have q := congrArg Fin.val e
      change i.val=B.q+d.val at q
      omega
    · intro a
      refine Fin.cases (motive:=fun a=>Id a.succ≠Fin.natAdd B.q (Fin.castAdd f d)) ?_ ?_ a
      · intro e
        have p := j.isLt
        have q := congrArg Fin.val e
        change j.val=B.q+d.val at q
        omega
      · intro c e
        have q := congrArg Fin.val e
        change B.q+(G c).val=B.q+d.val at q
        exact out c (Fin.ext (by omega))
  have eG a : dot (V (Id a)) (v (B.D d))=0 := by
    simpa only [V,Fin.addCases_right,Fin.addCases_left] using ext _ rawOut a
  exact B.height_nine_two_covers_two_selected_guards_with_retained_terminal P i j k ij ik jk rk G Gi d out
    iz jz r sG rp spG rel VI K0 sp y yl (fun j=>by simpa only [row1] using eY 1 j)
    (fun d j=>by simpa only [rowG] using eY d.succ.succ j)
    (by simpa only [row1] using eK k ik jk 1)
    (fun d=>by simpa only [rowG] using eK k ik jk d.succ.succ)
    (by simpa only [row1] using eG 1) (fun d=>by simpa only [rowG] using eG d.succ.succ)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
