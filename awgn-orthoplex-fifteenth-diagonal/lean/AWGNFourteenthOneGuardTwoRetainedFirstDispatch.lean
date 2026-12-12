import AWGNFourteenthOneGuardFirstTwoRetainedState
import AWGNFourteenthThreePairsTwoGuardsInitialOpposedClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_two_retained_first_pair_dispatch {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let Id : Fin 2→Fin (B.q+(B.b+f)) := Fin.cases (Fin.castAdd (B.b+f) i) (fun _=>Fin.natAdd B.q (Fin.castAdd f d))
    ∀ (I : Fin 2→Fin (B.q+(B.b+f))) (c : Fin 2→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∀ a,∃ b,Id b=I a) →
    let T := fun i : Fin (B.k j)=>v (B.A j i.succ)
    let U := fun i : Fin (B.k k)=>v (B.A k i.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    (P.cov i).pk.weight=0 ∧ ∃ r : R,0<r ∧ (∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) ∧
    ∃ _L : LowOneGuardInitialActivationSevenResidual B i j d P y,
      (∀ u l,B.A k u≠B.activatesOneSites i d l) ∧ CoordinateIndependent Q ∧
      (∀ a b,dot (P.W0 a) (Q b)=0) ∧ (∀ u a,dot (Q u) (y a)=0) ∧
      (∀ u,dot (Q u) (P.cov j).pk.val=0) ∧ (∀ u,dot (Q u) (P.cov k).pk.val=0) ∧
      (∀ u,dot (Q u) (v (B.D l))=0) := by
  intro V g Id I c Ii Iz cp cz ci out inc T U E Q
  obtain ⟨cov,z,zp,zz,_⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have e0 : V (Id 0)=(P.cov i).pk.val := by simp only [Id,V,Fin.cases_zero,Fin.addCases_left]
  have e1 : V (Id 1)=v (B.D d) := by
    change V (Id ((0:Fin 1).succ))=v (B.D d)
    simp only [Id,V,Fin.cases_succ,Fin.addCases_right,Fin.addCases_left]
  have iz : (P.cov i).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    simpa only [he,Id,g,Fin.cases_zero,Fin.addCases_left] using Iz a
  have cancel : PositivePairCancellation (P.cov i).pk.val (v (B.D d)) := by
    refine ⟨z 0,z 1,zp 0,zp 1,?_⟩
    intro u
    have h := congrFun zz u
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change z 0*V (Id 0) u+z 1*V (Id 1) u=0 at h
    rwa [e0,e1] at h
  obtain ⟨r,rp,opp⟩ := positive_pair_ratio cancel
  let spare := Fin.natAdd B.q (Fin.castAdd f l)
  have not (a : Fin 2) : Id a≠spare := by
    refine Fin.cases (motive:=fun a=>Id a≠spare) ?_ ?_ a
    · intro he
      have z := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) he
      change i.val=B.q+l.val at z
      have h := i.isLt
      omega
    · intro a he
      have z := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) he
      change B.q+d.val=B.q+l.val at z
      exact dl (Fin.ext (by omega))
  have miss a : I a≠spare := by
    obtain ⟨q,eq⟩ := inc a
    exact fun he=>not q (eq.trans he)
  obtain ⟨a,he⟩ := cov 1
  have gl : dot (v (B.D d)) (v (B.D l))=0 := by
    simpa only [he,e1,spare,V,Fin.addCases_right,Fin.addCases_left] using out spare miss a
  exact ⟨iz,r,rp,opp,B.one_guard_first_two_retained_state i j k ij ik jk d l gl P iz r rp opp K0 sp y yl⟩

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
