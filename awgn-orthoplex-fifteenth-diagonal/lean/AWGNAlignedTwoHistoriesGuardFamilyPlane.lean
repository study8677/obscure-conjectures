import AWGNPreparedFamilyPrependPlaneWithGuardFamily
import AWGNAlignedTwoHistoriesOneCoverPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem aligned_two_histories_guard_family_plane {m n a b e h f r : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {B : Fin (b+1)→CentroidBlock m} {G' : Fin h→Fin (n+7)→R}
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B G')
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ab : ∀ i j,A i≠B j) (sp : ∀ t,0<s t)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (D : Fin r→CentroidBlock m) (dg : ∀ a,D a∈base) (di : Function.Injective D)
    (da : ∀ d a,D d≠A a) (db : ∀ d a,D d≠B a) (df : ∀ d i,D d≠F i)
    (dn : ∀ a,∃ j,v (D a) j≠0)
    (dw : ∀ a,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (D a)) 0) 0)
    (dl : ∀ a j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (D a)) 0*Z t (D a) j) (v (D a) j))
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (ha : ∀ j,dot (N j) PA.val=0) (hp : ∀ j,dot (N j) PB.val=0)
    (hd : ∀ j a,dot (N j) (v (D a))=0) (hy : ∀ i j,dot (N j) (y i)=0) :
    let p : Fin 2→Fin (n+7)→R := Fin.cases PA.val (fun _=>PB.val)
    let w : Fin 2→R := Fin.cases PA.weight (fun _=>PB.weight)
    let V : Fin (2+(r+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun a=>v (D a)) y)
    let wgt : Fin (2+(r+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin r=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (2+r) (fun D=>D∈base) Z F (r+f)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(r+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,wgt (I i)=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=2→∀ j,(∀ i,I i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  intro p w V wgt
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let R' := R0.withExactScheduleSix L.σ time
  let F' : Fin (r+f)→CentroidBlock m := Fin.addCases D F
  have fg' j : F' j∈base := Fin.addCases (motive:=fun j=>F' j∈base)
    (fun j=>by simpa only [F',Fin.addCases_left] using dg j)
    (fun j=>by simpa only [F',Fin.addCases_right] using fg j) j
  have fi' : Function.Injective F' := fin_join_injective_disjoint _ _ di fi df
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F' i)) (Z (τ t) (F' j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg' i) (fg' j) (fun e=>ne (fi' e))
  have nzA (wt : PA.weight=0) : ∃ j,PA.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have h := PA.mass
    rw [wt,eq] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  have nzB (wt : PB.weight=0) : ∃ j,PB.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : PB.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have h := PB.mass
    rw [wt,eq] at h
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at h
    grind only
  rcases prepared_family_prepend_plane_with_guard_family (fun _ : Fin 1=>b) W Z o (fun D=>D∈base) s K S τ ts
    (fun t=>sp (τ t)) A ag (fun _=>B) (fun _=>bg) (fun _=>ab)
    (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun t=>L.θ (σ t)) (fun t _=>R'.θ (σ t))
    (fun t i=>le_of_lt (L.tp _ i)) (fun t=>L.tm (σ t))
    (fun t _ i=>le_of_lt (R'.tp _ i)) (fun t _=>R'.tm (σ t))
    PA.block (fun _=>PB.block) F fg fa (fun i _=>fb i) D dg di da (fun d _=>db d) df cap
    PA.val PA.weight nzA (fun _=>PB.val) (fun _=>PB.weight) (fun _=>nzB) y
    (fun i j=>limit_along_strict_steps _ _ (yl i j) τ ts)
    (fun a=>v (D a)) dn (fun a=>limit_along_strict_steps _ _ (dw a) τ ts)
    (fun a j=>limit_along_strict_steps _ _ (dl a j) τ ts) N Ni ha (fun _=>hp) hy (fun a j=>hd j a)
    PA.limW PA.limV (fun _=>PB.limW) (fun _=>PB.limV) with win|pkt
  · exact Or.inl (by simpa only [show 2+(r+f)-2=r+f by omega] using win)
  · exact Or.inr pkt

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
