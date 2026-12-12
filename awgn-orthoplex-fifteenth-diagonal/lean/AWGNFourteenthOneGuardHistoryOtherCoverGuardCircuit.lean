import AWGNFourteenthOneGuardHistoryCoverGuardTriangle
import AWGNContainedFullCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_secondary_history_other_cover_guard_circuit {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+1=2) (hj : B.k j=1) (hk : B.k k=1)
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jd : ∀ u l,B.A j u≠B.activatesOneSites i d l)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ) :
    let V : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases
      (Fin.cases X.val (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>(P.cov k).pk.val)))
      (Fin.addCases (fun _ : Fin 1=>v (B.D l)) y)
    let g : Fin (3+(1+f))→R := Fin.addCases
      (Fin.cases X.weight (Fin.cases (P.cov j).pk.weight (fun _ : Fin 1=>(P.cov k).pk.weight)))
      (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 3→Fin (3+(1+f))) (c : Fin 3→R),Function.Injective I → (∀ a,g (I a)=0) →
      (∀ a,0<c a) → coordinates (fun a=>V (I a)) c=(fun _=>0) →
      (∀ a,CoordinateIndependent (fun b=>V (I (omitFamilyIndex a b)))) →
      (∀ a,(∀ b,I b≠a)→∀ b,dot (V (I b)) (V a)=0) →
      (∀ a,∃ b : Fin 3,Fin.cases (Fin.castAdd (1+f) (0:Fin 3))
        (Fin.cases (Fin.castAdd (1+f) (2:Fin 3)) (fun _ : Fin 1=>Fin.natAdd 3 (Fin.castAdd f (0:Fin 1)))) b=I a) →
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let E := B.activatesOneProbes i d
    let Q := joinVectors E (joinVectors T U)
    CoordinateIndependent Q →
    (∀ a b,dot (P.W0 a) (Q b)=0) → (∀ u a,dot (Q u) (y a)=0) →
    (∀ u,dot (Q u) (P.cov j).pk.val=0) → (∀ u,dot (Q u) (P.cov k).pk.val=0) →
    (∀ u,dot (Q u) (v (B.D l))=0) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  intro V g I c Ii Iz cp cz ci out inc T U E Q qi qw qy qj qk qg
  let Id : Fin 3→Fin (3+(1+f)) := Fin.cases (Fin.castAdd (1+f) (0:Fin 3))
    (Fin.cases (Fin.castAdd (1+f) (2:Fin 3)) (fun _ : Fin 1=>Fin.natAdd 3 (Fin.castAdd f (0:Fin 1))))
  obtain ⟨cov,b,bp,bz,bi⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz ci
  have iz0 : X.weight=0 := by
    obtain ⟨a,he⟩ := cov 0
    simpa only [he,Id,g,Fin.addCases_left,Fin.cases_zero] using Iz a
  have iz1 : (P.cov k).pk.weight=0 := by
    obtain ⟨a,he⟩ := cov 1
    have q := Iz a
    rw [he] at q
    change g (Id ((0:Fin 2).succ))=0 at q
    simp only [Id,g,Fin.addCases_left,Fin.cases_succ,Fin.cases_zero] at q
    exact q
  have e0 : V (Id 0)=X.val := by
    change V (Id (0:Fin 3))=X.val
    simp only [Id,V,Fin.addCases_left,Fin.cases_zero]
  let D : Fin 2→Fin (n+7)→R := Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>v (B.D l))
  have ed t : V (Id t.succ)=D t := by
    refine Fin.cases (motive:=fun t=>V (Id t.succ)=D t) ?_ ?_ t
    · change V (Fin.castAdd (1+f) ((0:Fin 1).succ.succ))=(P.cov k).pk.val
      simp only [V,Fin.addCases_left,Fin.cases_succ]
    · intro t
      simp only [Id,V,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ,D]
  have eD : (fun t : Fin 2=>V (Id t.succ))=D := funext ed
  have bas : CoordinateIndependent D := eD ▸ bi
  let u : Fin 2→R := fun a=>(1/b 0)*b a.succ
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
  have outside (a : Fin f) (b : Fin 3) : dot (V (Id b)) (y a)=0 := by
    let fidx := Fin.natAdd 3 (Fin.natAdd 1 a)
    have sep l : I l≠fidx := by
      intro h
      have h' := Iz l
      rw [h] at h'
      simp only [fidx,g,Fin.addCases_right] at h'
      grind only
    obtain ⟨l,he⟩ := cov b
    simpa only [he,fidx,V,Fin.addCases_right] using out fidx sep l
  have fyj a : dot (P.cov k).pk.val (y a)=0 := by
    have h := outside a ((0:Fin 2).succ)
    rw [ed] at h
    exact h
  have gy a : dot (v (B.D l)) (y a)=0 := by
    have h := outside a ((1:Fin 2).succ)
    rw [ed] at h
    exact h
  let kd' := Fin.castAdd (1+f) (1:Fin 3)
  have sep a : I a≠kd' := by
    obtain ⟨b,he⟩ := inc a
    intro eq
    have w := congrArg (fun a : Fin (3+(1+f))=>a.val) (he.trans eq)
    have cases : b=0 ∨ b=1 ∨ b=2 := (by decide : ∀ b : Fin 3,b=0 ∨ b=1 ∨ b=2) b
    rcases cases with rfl|rfl|rfl
    · change 0=1 at w;omega
    · change 2=1 at w;omega
    · change 3=1 at w;omega
  have covk (t : Fin 3) : dot (V (Id t)) (P.cov j).pk.val=0 := by
    obtain ⟨a,he⟩ := cov t
    have q := out kd' sep a
    rw [he] at q
    exact q
  have gj : dot (P.cov k).pk.val (P.cov j).pk.val=0 := by
    have h := covk ((0:Fin 2).succ)
    rw [ed] at h
    exact h
  have gk : dot (v (B.D l)) (P.cov j).pk.val=0 := by
    have h := covk ((1:Fin 2).succ)
    rw [ed] at h
    exact h
  have norm a : X.val a= -(u 0*(P.cov k).pk.val a+u 1*v (B.D l) a) := by
    have h := congrFun eq a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change u 0*(P.cov k).pk.val a+u 1*v (B.D l) a= -(X.val a) at h
    grind only
  have orth m (im : i≠m) a b : dot (E a) (v (B.A m b))=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v (B.A m b))=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i m im a.succ b)
      (fun _=>by
        simp only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right]
        exact (dot_comm _ _).trans (B.ed m b d)) a
  exact B.one_guard_history_cover_guard_triangle i k j (Ne.symm jk) d l dl P K0 sp y yl (by omega) z L kd jd (orth k ik)
    (orth j ij) σ ss X iz0 iz1 (u 0) (u 1) (up 0) (up 1) (funext norm) bas gk gy gj fyj
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qk (Fin.castAdd (B.k j+B.k k) a))
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using qj (Fin.castAdd (B.k j+B.k k) a))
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
