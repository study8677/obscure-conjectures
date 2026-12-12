import AWGNFourteenthHeightNineTwoCoversThreeGuardsWithRetainedTerminal
import AWGNContainedFullCircuitReindex
import AWGNIndexedSimplexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

def FourteenthLowFamilyLabelsSevenResidual.twoCoversThreeGuardIndices {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hb : B.b=3) (i j : Fin B.q) :
      Fin 5→Fin (B.q+(B.b+f)) :=
  Fin.cases (Fin.castAdd (B.b+f) i) (Fin.cases (Fin.castAdd (B.b+f) j)
    (fun d=>Fin.natAdd B.q (Fin.castAdd f (Fin.cast hb.symm d))))

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_two_covers_three_guard_circuit_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hb : B.b=3)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : B.k i+B.k j+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let w : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 5→Fin (B.q+(B.b+f))) (c : Fin 5→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (∀ a,∃ b,B.twoCoversThreeGuardIndices hb i j b=I a) →
      Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  intro V w I c Ii Iz cp cz bas ort inc
  let Id := B.twoCoversThreeGuardIndices hb i j
  let M z := (P.cov z).pk.val
  obtain ⟨cov,u,up,uz,ui⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bas
  have row0 : V (Id 0)=M i := by simp only [Id,twoCoversThreeGuardIndices,Fin.cases_zero,V,Fin.addCases_left,M]
  have row1 : V (Id 1)=M j := by
    change V (Id ((0:Fin 4).succ))=M j
    simp only [Id,twoCoversThreeGuardIndices,Fin.cases_succ,Fin.cases_zero,V,Fin.addCases_left,M]
  have rowG (d : Fin 3) : V (Id d.succ.succ)=v (B.D (Fin.cast hb.symm d)) := by
    simp only [Id,twoCoversThreeGuardIndices,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov 0
    simpa only [e,Id,twoCoversThreeGuardIndices,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  have jz : (P.cov j).pk.weight=0 := by
    obtain ⟨k,e⟩ := cov ((0:Fin 4).succ)
    simpa only [e,Id,twoCoversThreeGuardIndices,Fin.cases_succ,Fin.cases_zero,w,Fin.addCases_left] using Iz k
  let gc (d : Fin B.b) := u (Fin.cast hb d).succ.succ
  let r := u 1/u 0
  let sG d := gc d/u 0
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ (up 1) (up 0)).2.2.2
  have spG d : 0<sG d := (dual_positive_quantities_nonzero _ _ (up ((Fin.cast hb d).succ.succ)) (up 0)).2.2.2
  have rel a : M i a+r*M j a+coordinates (fun d=>v (B.D d)) sG a=0 := by
    have z := congrFun uz a
    change finSum (fun t=>u t*V (Id t) a)=0 at z
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ] at z
    change u 0*V (Id 0) a+(u 1*V (Id 1) a+
      finSum (fun d : Fin 3=>u d.succ.succ*V (Id d.succ.succ) a))=0 at z
    rw [row0,row1] at z
    have gEq : finSum (fun d : Fin 3=>u d.succ.succ*V (Id d.succ.succ) a)=coordinates (fun d=>v (B.D d)) gc a := by
      simp only [rowG,coordinates]
      have same : (fun d : Fin 3=>u d.succ.succ*v (B.D (Fin.cast hb.symm d)) a)=
          (fun d : Fin 3=>gc (Fin.cast hb.symm d)*v (B.D (Fin.cast hb.symm d)) a) := by
        funext d
        have e : Fin.cast hb (Fin.cast hb.symm d)=d := Fin.ext rfl
        simp only [gc,e]
      rw [same]
      exact finSum_cast_real hb.symm (fun d=>gc d*v (B.D d) a)
    rw [gEq] at z
    have nz : u 0≠0 := by have p:=up 0;grind only
    have scale : sG=(fun d=>(1/u 0)*gc d) := funext (fun d=>by dsimp [sG];grind only)
    rw [scale,AwgnFieldProjection.coordinates_scale]
    have id := div_mul_cancel (a:=(1:R)) nz
    have rr := div_mul_cancel (a:=u 1) nz
    change r*u 0=u 1 at rr
    have l := congrArg (fun x:R=>x*(1/u 0)) z
    grind only
  have dim : B.b+1=4 := by omega
  have VI : CoordinateIndependent (Fin.cases (M j) (fun d=>v (B.D d))) := by
    have a := independent_rows_cast dim (fun d : Fin 4=>V (Id d.succ)) ui
    have E : (fun d : Fin (B.b+1)=>V (Id (Fin.cast dim d).succ))=Fin.cases (M j) (fun d=>v (B.D d)) := by
      funext d
      refine Fin.cases (motive:=fun d=>V (Id (Fin.cast dim d).succ)=Fin.cases (M j) (fun d=>v (B.D d)) d) ?_ ?_ d
      · exact row1
      · intro d
        have q : Fin.cast dim d.succ=(Fin.cast hb d).succ := Fin.ext rfl
        have eq : Fin.cast hb.symm (Fin.cast hb d)=d := Fin.ext rfl
        rw [q,rowG,eq,Fin.cases_succ]
    exact E ▸ a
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
        change B.q+d.val=B.q+(B.b+f'.val) at q
        have p:=d.isLt;omega
  have keepOut k (ik : i≠k) (jk : j≠k) a : Id a≠Fin.castAdd (B.b+f) k := by
    refine Fin.cases (motive:=fun a=>Id a≠Fin.castAdd (B.b+f) k) ?_ ?_ a
    · exact fun e=>ik (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) e))
    · intro a
      refine Fin.cases (motive:=fun a=>Id a.succ≠Fin.castAdd (B.b+f) k) ?_ ?_ a
      · exact fun e=>jk (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) e))
      · intro d e
        have p := k.isLt
        have q := congrArg Fin.val e
        change B.q+d.val=k.val at q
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
  have dy d j : dot (v (B.D d)) (y j)=0 := by
    have e : Fin.cast hb.symm (Fin.cast hb d)=d := Fin.ext rfl
    simpa only [rowG,e] using eY (Fin.cast hb d).succ.succ j
  have dk d k (ik : i≠k) (jk : j≠k) : dot (v (B.D d)) (M k)=0 := by
    have e : Fin.cast hb.symm (Fin.cast hb d)=d := Fin.ext rfl
    simpa only [rowG,e] using eK k ik jk (Fin.cast hb d).succ.succ
  exact B.height_nine_two_covers_three_guards_with_retained_terminal P i j k ij ik jk rk hb
    iz jz r sG rp spG rel VI K0 sp y yl (fun j=>by simpa only [row1] using eY 1 j) dy
    (by simpa only [row1] using eK k ik jk 1) (fun d=>dk d k ik jk)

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
