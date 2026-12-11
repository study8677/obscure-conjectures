import AWGNFourPairOneRegularAllRaysClosedSix
import AWGNWeightedTwelfthFourPairWitness
import AWGNTenthWeightedFourPairsSingletonSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 5000000 in
theorem TenthLowFamilyLabelsSixResidual.four_pair_one_guard_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+6)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
    (hq : B.q=4) (hb : B.b=1) (pair : ∀ i,B.k i=1)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((3+f:Nat):R))*(((3+f:Nat):R))-((3+f:Nat):R))-ε≤orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) := by
  let ix := Fin.cast hq.symm
  let d : Fin B.b := Fin.cast hb.symm (0:Fin 1)
  have eq (i : Fin 4) : B.k (ix i)+1=2 := by rw [pair]
  let I := fun i (j : Fin 2)=>Fin.cast (eq i).symm j
  let A := fun i j=>B.A (ix i) (I i j)
  let l := fun i j=>B.l (ix i) (I i j)
  have ii : Function.Injective ix := fun i j e=>Fin.ext (congrArg (fun i : Fin B.q=>i.val) e)
  have ai i : Function.Injective (A i) := fun a b e=>Fin.ext
    (congrArg (fun j : Fin (B.k (ix i)+1)=>j.val) (B.ai (ix i) e))
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let s := fun q=>B.l (ix i) q*v (B.A (ix i) q) j
    change finSum (fun k : Fin 2=>s (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm s).trans (congrFun (B.lz (ix i)) j)
  have rank : countSites C.singularTails=n := by
    have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    omega
  have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  exact four_pair_one_regular_all_rays_closed_six C full reg ho X hX T rank K hk0 ht hT cap
    w ω v h0 hw lim mass A (B.D d) (fun i j=>B.am (ix i) (I i j)) ai (B.dm d)
    (fun i j=>B.da d (ix i) (I i j)) (fun i j ne a b=>B.dis _ _ (fun e=>ne (ii e)) _ _)
    (fun i j=>B.az (ix i) (I i j)) (B.dz d) l (fun i j=>B.lp (ix i) (I i j)) lz
    B.F B.fm B.fi (fun i j a=>B.fa i (ix j) (I j a)) (B.df d) (fun i j=>v (B.F i) j/ω (B.F i))
    (fun i j=>finite _ (B.fm i) (B.fp i) j) φ φ0 φ1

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
