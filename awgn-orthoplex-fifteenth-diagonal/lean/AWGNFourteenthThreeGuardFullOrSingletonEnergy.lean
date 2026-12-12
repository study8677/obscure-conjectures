import AWGNFourSimplexesThreeGuardsFullOrSingletonSeven
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNDependentFamilyEnergyFive
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem simplex_label_eq_after_cast {m q : Nat} {a : Fin q→Nat}
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) {i j : Fin q} (eq : i=j)
    (u : Fin (a j+1)) :
    A i (Fin.cast (congrArg (fun z=>a z+1) eq.symm) u)=A j u := by
  subst j
  rfl

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_guard_full_or_singleton_energy {m n f h : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (ht : ∀ t,0<T t) (K : R) (hk : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) (centroidBlocks C) ω v h)
    (hh : h=11) (hq : B.q=4) (hb : B.b=3)
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+4:Nat):R))*(((f+4:Nat):R))-((f+4:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) ∨
    (∃ i : Fin 4,((P.cov (Fin.cast hq.symm i)).pk).weight=0 ∧ ∃ c : Fin 3→R,
      (∀ j,0≤c j) ∧ (∃ u w,u≠w ∧ 0<c u ∧ 0<c w) ∧ (∃ a,c a=0) ∧
      ((P.cov (Fin.cast hq.symm i)).pk).val=(fun k=>
        -(coordinates (fun j=>v (B.D (Fin.cast hb.symm j))) c k))) := by
  classical
  let Z := centroidCodeScaled X T
  let s := fun t=>(1:R)/T t
  have sp t : 0<s t := inverse_positive_of_positive _ (ht t)
  let ix := Fin.cast hq.symm
  let dx := Fin.cast hb.symm
  have ixI : Function.Injective ix := fun i j e=>Fin.ext (congrArg (fun u : Fin B.q=>u.val) e)
  have dxI : Function.Injective dx := fun i j e=>Fin.ext (congrArg (fun u : Fin B.b=>u.val) e)
  let a := fun i=>B.k (ix i)
  let A := fun i=>B.A (ix i)
  let D := fun i=>B.D (dx i)
  let l := fun i=>B.l (ix i)
  let pk := fun i=>(P.cov (ix i)).pk
  have ha : B.a=4 := by have E:=B.height_count;omega
  let old := fun i : Fin 4=>B.pick (Fin.cast ha.symm i)
  have eq i : ix (Fin.cast hq (old i).1)=(old i).1 := Fin.ext rfl
  let pick : Fin 4→Sigma (fun i : Fin 4=>Fin (a i+1)) :=
    fun i=>⟨Fin.cast hq (old i).1, Fin.cast (congrArg (fun z=>B.k z+1) (eq i).symm) (old i).2⟩
  have ep i : A (pick i).1 (pick i).2=B.A (old i).1 (old i).2 := simplex_label_eq_after_cast B.A (eq i) (old i).2
  have ei : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)) := by
    rw [show (fun i=>v (A (pick i).1 (pick i).2))=(fun i=>v (B.A (old i).1 (old i).2)) from funext (fun i=>congrArg v (ep i))]
    exact independent_rows_cast ha.symm _ B.ei
  have dI : CoordinateIndependent (fun i=>v (D i)) := independent_rows_cast hb.symm _ B.dd
  have aa i j (e : i≠j) u w : A i u≠A j w := B.dis _ _ (fun h=>e (ixI h)) _ _
  have ready i (wz : (pk i).weight=0) : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o
      (fun D=>D∈centroidBlocks C) (A i) s K P.H P.Q P.S P.G P.frame v (pk i)) :=
    (P.cov (ix i)).centered P.WL P.frame (B.am _) wz (B.lp _) (B.lm _) (B.lz _) (fun u=>P.iv _ (B.am _ u))
  have result := four_simplexes_three_guards_full_or_single_seven a P.W P.W0 P.WL Z P.o
    (fun D=>D∈centroidBlocks C) A (fun i=>B.am (ix i)) aa B.F B.fm B.fi (fun i j=>B.fa i (ix j))
    s K P.H P.Q P.S P.G hk sp P.frame ω v (fun i=>B.az (ix i)) l (fun i=>B.lp (ix i)) (fun i=>B.lz (ix i))
    D (fun i=>B.dm (dx i)) (fun i=>B.dz (dx i)) (fun i j=>B.da (dx i) (ix j)) (fun i=>B.df (dx i))
    pick ei dI (fun i j r=>B.ed (ix i) j (dx r)) (fun i j ne=>B.doff _ _ (fun h=>ne (dxI h)))
    pk (fun i=>B.ai (ix i)) (fun i j e=>dxI (B.di e)) (fun i=>B.tail_independent (ix i)) ready y yL P.iw P.iv
  rcases result with win|ed|⟨i,τ,ts,θ,θp,θm,ed⟩|proper
  · obtain ⟨win⟩ := win
    refine Or.inl ⟨win.σ,win.ss,?_⟩
    simpa only [Nat.add_comm 4 f] using win.energy C full reg ho X hX T B.fm B.fi (by omega) φ φ0 φ1
  · refine Or.inl ⟨id,(fun t=>Nat.lt_succ_self t),?_⟩
    have E := dependent_family_target_dot_edges_energy a (by omega) C full reg ho X hX T A B.F
      (fun i=>B.am (ix i)) B.fm (fun i j k=>Ne.symm (B.fa k (ix i) j)) aa B.fi
      (fun t i=>(pk i).α t) (fun t i j=>le_of_lt ((pk i).ap t j)) (fun t i=>(pk i).am t) φ φ0 φ1 ed
    simpa only [id,Nat.add_comm 4 f] using E
  · refine Or.inl ⟨τ,ts,?_⟩
    let rest := omitFamilyIndex i
    have avoid j : rest j≠i := omitFamilyIndex_not i j
    have oi : Function.Injective rest := omitFamilyIndex_inj i
    let M : Fin ((a i+1)+3)→CentroidBlock m := Fin.addCases (A i) D
    have mem j : M j∈centroidBlocks C := Fin.addCases (motive:=fun j=>M j∈centroidBlocks C)
      (fun j=>by simpa only [M,Fin.addCases_left] using B.am (ix i) j)
      (fun j=>by simpa only [M,Fin.addCases_right] using B.dm (dx j)) j
    have dis j k u : M j≠A (rest k) u := Fin.addCases (motive:=fun j=>M j≠A (rest k) u)
      (fun j=>by simpa only [M,Fin.addCases_left] using aa _ _ (Ne.symm (avoid k)) j u)
      (fun j=>by simpa only [M,Fin.addCases_right] using B.da (dx j) (ix (rest k)) u) j
    have df j k : M j≠B.F k := Fin.addCases (motive:=fun j=>M j≠B.F k)
      (fun j=>by simpa only [M,Fin.addCases_left] using Ne.symm (B.fa k (ix i) j))
      (fun j=>by simpa only [M,Fin.addCases_right] using B.df (dx j) k) j
    have E := mixed_first_dependent_simplex_family_energy (fun j=>a (rest j)) C full reg ho
      (fun t=>X (τ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) τ ts) (fun t=>T (τ t))
      M (fun j=>A (rest j)) B.F mem (fun j=>B.am (ix (rest j))) B.fm dis df
      (fun j u k=>Ne.symm (B.fa k (ix (rest j)) u)) (fun j k ne=>aa _ _ (fun e=>ne (oi e))) B.fi θ
      (fun t j=>(pk (rest j)).α (τ t)) θp θm (fun t j u=>le_of_lt ((pk (rest j)).ap (τ t) u))
      (fun t j=>(pk (rest j)).am (τ t)) φ φ0 φ1 ed
    have keys : (3+f)+1=f+4 := by omega
    simpa only [keys] using E
  · exact Or.inr proper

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
