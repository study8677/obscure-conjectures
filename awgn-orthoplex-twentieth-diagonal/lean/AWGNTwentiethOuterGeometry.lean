import AWGNTwentiethRemainingTen
import AWGNIndexedRegularFrameDeletion
import AWGNCodimThreeOnlyTwoPairsSingleton
import AWGNAllSingularCodimensionTwo
import AWGNPhysicalOppositeTransfer
import AWGNPhysicalRankKEnergy
import AWGNPhysicalRankOneEnergy
import AWGNGenericAllSingularCodimFour
import OrderedFieldIndexedRank
import AWGNLimitCode

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

def TwentiethRemainingSix (r : Nat) (K : R) (φ : R→R) : Prop :=
  ∀ (V : Fin (r+r+16)→Fin (r+18)→R)
      (Z : Nat→Fin (r+r+16)→Fin (r+18)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+18))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+16)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+4 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)

def TwentiethRemainingFive (r : Nat) (K : R) (φ : R→R) : Prop :=
  ∀ (V : Fin (r+r+16)→Fin (r+18)→R)
      (Z : Nat→Fin (r+r+16)→Fin (r+18)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+18))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+16)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)

def TwentiethRemainingSeven (r : Nat) (K : R) (φ : R→R) : Prop :=
  ∀ (V : Fin (r+r+16)→Fin (r+18)→R)
      (Z : Nat→Fin (r+r+16)→Fin (r+18)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+18))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+16)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+5 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)


def TwentiethRemainingEight (r : Nat) (K : R) (φ : R→R) : Prop :=
  ∀ (V : Fin (r+r+16)→Fin (r+18)→R)
      (Z : Nat→Fin (r+r+16)→Fin (r+18)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+18))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+16)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+6 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)


def TwentiethRemainingNine (r : Nat) (K : R) (φ : R→R) : Prop :=
  ∀ (V : Fin (r+r+16)→Fin (r+18)→R)
      (Z : Nat→Fin (r+r+16)→Fin (r+18)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+18))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+16)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+7 → C.regularBlocks=[] →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)


set_option maxHeartbeats 10000000 in
theorem twentieth_diagonal_outer_geometry_given_deletion {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+16)→Fin (r+18)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (previous : ∀ p : Nat, 1≤p → p≤16 →
      ∀ (Y : Nat→Fin ((r+r+16)-p)→Fin ((r+18)-p)→R) (U : Nat→R) (K' : R),
      DivergesPositively U → (∀ t,0<U t) → 0≤K' → (∀ t i,dot (Y t i) (Y t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K') →
      ∀ ψ : R→R,(∀ a,0≤ψ a) → (∀ a,1+a≤ψ a) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy ψ (U t*U t) (Y t))
        (remaining5 : TwentiethRemainingFive r K φ)
        (remaining6 : TwentiethRemainingSix r K φ)
        (remaining7 : TwentiethRemainingSeven r K φ)
        (remaining8 : TwentiethRemainingEight r K φ)
        (remaining9 : TwentiethRemainingNine r K φ)
        (remaining10 : TwentiethRemainingTen r K φ) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro ζ hζ
  obtain ⟨σ,hσ,V,hV⟩ := AwgnSphere.unit_sphere_code_subsequence (fun t=>X (ζ t)) (fun t=>hu (ζ t))
  let q := fun t=>ζ (σ t)
  let Z := fun t=>X (q t)
  let U := fun t=>T (q t)
  let s := fun t=>U t*U t
  have hU : DivergesPositively U :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  have hUp t : 0<U t := ht (q t)
  have hZu t i : dot (Z t i) (Z t i)=1 := hu (q t) i
  have hZcap t i j (ne : i≠j) : s t*dot (Z t i) (Z t j)≤K := cap (q t) i j ne
  have sd := positive_divergence_square U hU
  have sp t : 0<s t := AwgnFieldToolkit.mul_pos (hUp t) (hUp t)
  have sg : AwgnSphere.TendsPositiveInfinity s := by
    intro M
    obtain ⟨N,H⟩ := sd M
    exact ⟨N,fun t ht=>AwgnFieldToolkit.le_of_lt (H t ht)⟩
  obtain ⟨vunit,voff⟩ := AwgnSphere.converging_unit_code_limit Z V s K hk hZu hV sg
    (fun i j ne=>⟨0,fun t _=>hZcap t i j ne⟩)
  obtain ⟨L,O,hPerm,hConn,ho⟩ := AwgnFieldProjection.unrestricted_components V vunit voff
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O hConn
  have Hn := hPerm.symm.nodup (List.nodup_finRange _)
  have Hc := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at Hc
  have Hcount : countSites L=(r+18)+(r-2) := by omega
  have Hk : 1<r-2 := by omega
  refine ⟨σ,?_⟩
  have finish_reg (c : 1≤countSites C.regularBlocks ∧ countSites C.regularBlocks≤16) :
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (U t*U t) (Z t) := by
    let p := countSites C.regularBlocks
    have hp : 1≤p := c.1
    have ph : p≤16 := c.2
    exact lower_after_deleting_indexed_regular_frame (p:=p) (n:=(r+r+16)-p) (d:=(r+18)-p)
      C hPerm ho rfl (by omega) (by omega) Z U K _
      hV hU hUp hk hZu vunit voff hZcap φ hφ0 hφ1 (previous p hp ph)
  have nonempty B (bm : B∈C.regularBlocks) : 0<B.count :=
    (hConn B (C.whole_reorder.symm.subset (List.mem_append_left _ bm))).nonempty
  have rank : C.singularCount=r-2 ∨ C.singularCount=(r-2)+1 ∨
      C.singularCount=(r-2)+2 ∨ C.singularCount=(r-2)+3 ∨ C.singularCount=(r-2)+4 ∨ C.singularCount=(r-2)+5 ∨ C.singularCount=(r-2)+6 ∨ C.singularCount=(r-2)+7 ∨ C.singularCount=(r-2)+8 ∨ C.singularCount=(r-2)+9 ∨ C.singularCount=(r-2)+10 := by
    obtain ⟨Hb,S,hi,_⟩ := C.kept_summary
    have W := AwgnFieldProjection.pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
    omega
  rcases rank with H|H|H|H|H|H|H|H|H|H|H
  · exact physical_rank_k_ordered_energy C Hcount H Hk ho vunit hConn Hn voff Z hV s K hk sp hZcap φ hφ0 hφ1
  · exact physical_rank_one_ordered_energy C Hcount H Hk ho vunit Hn hConn voff Z hV s K hk sp hZcap sd φ hφ0 hφ1
  · have ub := AwgnFieldProjection.regular_site_count_le_excess C 16 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · have reg := AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze
      have Kc := C.kept_summary.1
      have KC : countSites C.keptBlocks=(r+16) := by omega
      exact all_singular_codimension_two_lower (by omega : 1≤r-2) C hPerm reg ho KC H
        Z hV U hU hUp K hk hZcap hZu φ hφ0 hφ1
    · exact finish_reg ⟨by omega,ub⟩
  · have ub := AwgnFieldProjection.regular_site_count_le_excess C 14 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · have reg := AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze
      have input : AllSingularCodimThreeInput (k:=r-2) (a:=(r+15)) Z :=
        ⟨V,L,O,C,hV,vunit,voff,hPerm,ho,hConn,H,reg⟩
      exact all_singular_codim_three_square_lower (by omega) (by omega) Z U K hU hUp hk hZu hZcap φ hφ0 hφ1 input
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+2 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 12 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact all_singular_codimension_four_lower (a:=r+14) (k:=r-2) (by omega) (by omega)
        Z U K hU hUp hk hZu hZcap φ hφ0 hφ1 vunit voff hV C hPerm ho hConn (by omega)
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+3 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 10 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact remaining5 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+4 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 8 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact remaining6 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+5 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 6 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact remaining7 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+6 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 4 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact remaining8 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+7 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 2 (by omega)
    by_cases ze : countSites C.regularBlocks=0
    · exact remaining9 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
        (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty ze)
    · exact finish_reg ⟨by omega,by omega⟩
  · have HRK : C.singularCount=r+8 := by omega
    have ub := AwgnFieldProjection.regular_site_count_le_excess C 0 (by omega)
    exact remaining10 V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn HRK
      (AwgnFieldProjection.regular_empty_of_zero_sites C.regularBlocks nonempty (by omega))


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
