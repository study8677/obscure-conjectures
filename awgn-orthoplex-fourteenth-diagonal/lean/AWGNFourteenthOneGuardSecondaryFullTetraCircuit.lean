import AWGNFourteenthOneGuardSecondaryFullTetraTerminal
import AWGNContainedFullCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_secondary_full_tetra_circuit {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1)
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ) :
    let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases
      (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
      (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
    let g : Fin (3+(1+f))→R := Fin.addCases
      (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
      (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (3+(1+f))) (c : Fin 4→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro V g I c Ii Iz cp cz ci out T U E Q qi qw qy qj qk qg
  let Id : Fin 4→Fin (3+(1+f)) := fun a=>⟨a.val,by have h:=a.isLt;omega⟩
  have ii (a : Fin 3) : Id (Fin.castAdd 1 a)=Fin.castAdd (1+f) a := Fin.ext rfl
  have il : Id 3=Fin.natAdd 3 (Fin.castAdd f (0:Fin 1)) := Fin.ext rfl
  have vn (a : Fin (3+(1+f))) : g a=0→a.val<4 := by
    refine Fin.addCases (motive:=fun a=>g a=0→a.val<4) ?_ ?_ a
    · intro u _
      have h:=u.isLt
      change u.val<4
      omega
    · intro u
      refine Fin.addCases (motive:=fun u=>g (Fin.natAdd 3 u)=0→(Fin.natAdd 3 u).val<4) ?_ ?_ u
      · intro d _
        have h:=d.isLt
        change 3+d.val<4
        omega
      · intro l h
        simp only [g,Fin.addCases_right] at h
        grind only
  have inc a : ∃ b,Id b=I a := ⟨⟨(I a).val,vn _ (Iz a)⟩,Fin.ext rfl⟩
  obtain ⟨cov,b,bp,bz,bi⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have iz0 : X.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    have h0 : Id 0=Fin.castAdd (1+f) (0:Fin 3) := Fin.ext rfl
    simpa only [he,h0,g,Fin.addCases_left,Fin.cases_zero] using Iz a
  have iz1 : (P.cov j).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 1
    have q := Iz a
    rw [he] at q
    change g (Id (Fin.castAdd 1 ((0:Fin 2).succ)))=0 at q
    simpa only [ii,g,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] using q
  have iz2 : (P.cov k).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 2
    have q := Iz a
    rw [he] at q
    change g (Id (Fin.castAdd 1 ((0:Fin 1).succ.succ)))=0 at q
    simpa only [ii,g,Fin.addCases_left,Fin.cases_succ] using q
  have e0 : V (Id 0)=X.val := by
    change V (Id (Fin.castAdd 1 (0:Fin 3)))=X.val
    simp only [ii,V,Fin.addCases_left,Fin.cases_zero]
  let D : Fin 3→Fin (n+7)→R := Fin.addCases (m:=2) (n:=1)
    (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)) (fun _=>v (B.D l))
  have ed t : V (Id t.succ)=D t := by
    have hh : t=0 ∨ t=1 ∨ t=2 := (by decide : ∀ t : Fin 3,t=0 ∨ t=1 ∨ t=2) t
    rcases hh with rfl|rfl|rfl
    · change V (Id (Fin.castAdd 1 ((0:Fin 2).succ)))=(P.cov j).pk.val
      simp only [ii,V,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero]
    · change V (Id (Fin.castAdd 1 ((0:Fin 1).succ.succ)))=(P.cov k).pk.val
      simp only [ii,V,Fin.addCases_left,Fin.cases_succ]
    · change V (Id 3)=v (B.D l)
      simp only [il,V,Fin.addCases_right,Fin.addCases_left]
  have eD : (fun t : Fin 3=>V (Id t.succ))=D := funext ed
  have bas : CoordinateIndependent D := eD ▸ bi
  let u : Fin 3→R := fun a=>(1/b 0)*b a.succ
  have up a : 0<u a := AwgnFieldToolkit.mul_pos (inverse_positive_of_positive _ (bp 0)) (bp a.succ)
  have eq : coordinates D u=(fun a=> -(X.val a)) := by
    funext a
    have h := congrFun bz a
    change finSum (fun t=>b t*V (Id t) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ,e0] at h
    simp only [ed] at h
    change b 0*X.val a+coordinates D (fun a=>b a.succ) a=0 at h
    simp only [u,AwgnFieldProjection.coordinates_scale]
    have ne : b 0≠0 := by have p:=bp 0;grind only
    have a0 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne
    have z' := congrArg (fun x:R=>x*(1/b 0)) h
    grind only
  have outside (a : Fin f) (b : Fin 4) : dot (V (Id b)) (y a)=0 := by
    let fidx := Fin.natAdd 3 (Fin.natAdd 1 a)
    have sep l : I l≠fidx := by
      intro h
      have h' := Iz l
      rw [h] at h'
      simp only [fidx,g,Fin.addCases_right] at h'
      grind only
    obtain ⟨l,he⟩ := cov b
    simpa only [he,fidx,V,Fin.addCases_right] using out fidx sep l
  have fyj a : dot (P.cov j).pk.val (y a)=0 := by
    have h := outside a ((0:Fin 3).succ)
    rw [ed] at h
    exact h
  have fyk a : dot (P.cov k).pk.val (y a)=0 := by
    have h := outside a ((1:Fin 3).succ)
    rw [ed] at h
    exact h
  have gy a : dot (v (B.D l)) (y a)=0 := by
    have h := outside a ((2:Fin 3).succ)
    rw [ed] at h
    exact h
  exact B.one_guard_secondary_full_tetra_terminal i j k jk d l dl P K0 sp y yl rank hj hk L kd σ ss X
    iz0 iz1 iz2 u up eq bas fyj fyk gy qi qw qy qj qk qg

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
