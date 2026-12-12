import AWGNFourteenthAfterThroughHeightSix
import AWGNActualFullTailRankOneAllSingularEnergySeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

private theorem rank_six_simplex_label_eq_after_cast {m q : Nat} {a : Fin q→Nat}
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) {i j : Fin q} (eq : i=j)
    (u : Fin (a j+1)) :
    A i (Fin.cast (congrArg (fun z=>a z+1) eq.symm) u)=A j u := by
  subst j
  rfl

private theorem rank_six_target_arithmetic (f h q q' k : Nat)
    (hq : q'=q+2) (hh : h=q'+6) (key : f+h-7=k) : q+1+f=k := by omega

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_rank_six_all_singular {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+10)→Fin (r+12)→R)
      (Z : Nat→Fin (r+r+10)→Fin (r+12)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+12))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+10)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+5 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 7≤h → h≤11 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          (∀ (_hh : h=11) (hq : B.q=4) (hb : B.b=3),
            ∃ i : Fin 4,((P.cov (Fin.cast hq.symm i)).pk).weight=0 ∧ ∃ c : Fin 3→R,
              (∀ j,0≤c j) ∧ (∃ a,0<c a) ∧ (∃ a,c a=0) ∧
              ((P.cov (Fin.cast hq.symm i)).pk).val=(fun k=>
                -(AwgnFieldProjection.coordinates (fun j=>v (B.D (Fin.cast hb.symm j))) c k))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ 7≤h ∧ 3≤B.k j ∧ B.k j≤4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            (∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
            ∃ (i j : Fin B.q),i≠j ∧ 7≤h ∧ 2≤B.k j ∧
              ∃ H : LowAllGuardsInitialActivationSevenResidual B i j P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          ¬(h=B.q+6 ∧ B.b=0) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_through_height_six_rank_seven hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit' yL proper easy opp single allG
  by_cases hit : h=B.q+6 ∧ B.b=0
  · let q := B.q-2
    have hq : B.q=q+2 := by have H:=B.multi;dsimp [q];omega
    let ix := Fin.cast hq.symm
    have ixI : Function.Injective ix := fun i j e=>Fin.ext (congrArg (fun u : Fin B.q=>u.val) e)
    let a := fun i=>B.k (ix i)
    let A := fun i=>B.A (ix i)
    let l := fun i=>B.l (ix i)
    have ha : B.a=6 := by have E:=B.height_count;omega
    let old := fun i : Fin 6=>B.pick (Fin.cast ha.symm i)
    have eq i : ix (Fin.cast hq (old i).1)=(old i).1 := Fin.ext rfl
    let pick : Fin 6→Sigma (fun i : Fin (q+2)=>Fin (a i+1)) :=
      fun i=>⟨Fin.cast hq (old i).1, Fin.cast (congrArg (fun z=>B.k z+1) (eq i).symm) (old i).2⟩
    have ep i : A (pick i).1 (pick i).2=B.A (old i).1 (old i).2 :=
      rank_six_simplex_label_eq_after_cast B.A (eq i) (old i).2
    have ei : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)) := by
      rw [show (fun i=>v (A (pick i).1 (pick i).2))=(fun i=>v (B.A (old i).1 (old i).2)) from funext (fun i=>congrArg v (ep i))]
      exact independent_rows_cast ha.symm _ B.ei
    have aa i j (e : i≠j) u w' : A i u≠A j w' := B.dis _ _ (fun z=>e (ixI z)) _ _
    have cnt : countSites C.singularTails=r+5 := by
      have len := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      have spl := C.split_cardinalities.1
      have reg0 : countSites C.regularBlocks=0 := by simp [reg,countSites]
      omega
    have hU' : DivergesPositively (fun t=>U (σ t)) := by
      intro c
      obtain ⟨N,lim⟩ := hU c
      exact ⟨N,fun t ht=>lim _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
    have lv D' (dm : D'∈centroidBlocks C) j :
        RealConverges (fun t=>w (σ t) D'*centroidCodeScaled (fun t=>Z (σ t)) (fun t=>U (σ t)) t D' j) (v D' j) := by
      have L := limit_along_strict_steps _ _ (vl D' dm j) σ ss
      unfold centroidCodeScaled
      have E : (fun t=>w (σ t) D'*(U (σ t)*D'.center Z (σ t) j))=
          (fun t=>w (σ t) D'*U (σ t)*D'.center Z (σ t) j) := by
        funext t
        grind only
      change RealConverges (fun t=>w (σ t) D'*(U (σ t)*D'.center Z (σ t) j)) (v D' j)
      rwa [E]
    obtain ⟨τ,ts,low⟩ := actual_full_tail_rank_one_all_singular_energy_seven C full reg ho (fun t=>Z (σ t))
      (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) cnt K hk (fun t=>Up _) hU'
      (fun t=>Ucap (σ t)) (fun t=>w (σ t)) ω v (fun t=>w0 (σ t))
      (fun D' dm=>limit_along_strict_steps _ _ (wl D' dm) σ ss) lv mass
      a A (fun i=>B.am (ix i)) (fun i=>B.ai (ix i)) aa (fun i=>B.az (ix i))
      (fun i j ne=>B.ao (ix i) (ix j) (fun h=>ne (ixI h)))
      l (fun i=>B.lp (ix i)) (fun i=>B.lm (ix i)) (fun i=>B.lz (ix i))
      (fun i=>B.aff (ix i)) (fun i=>B.tail_independent (ix i)) pick ei
      B.F B.fm B.fi (fun i j=>B.fa i (ix j))
      (fun i j=>v (B.F i) j/ω (B.F i)) yL φ hφ0 hφ1
    have target := rank_six_target_arithmetic f h q B.q (r-2) hq hit.1 key
    exact ⟨τ,by simpa only [target] using low⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit' yL proper easy opp single allG hit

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
