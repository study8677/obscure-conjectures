import AWGNPlanarGeneralSelector
import AWGNBoundedPhysicalFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec finSum_partition finSum_succ finSum_zero_size)
open PlanarAux (Point score planarListSum planar_general_select)

def fourthNormalPoint {k : Nat} (v : Fin ((k+2)+2)→R) : Point :=
  ⟨v (Fin.natAdd (k+2) (0:Fin 2)),v (Fin.natAdd (k+2) (1:Fin 2))⟩

theorem fourth_normal_point_score {k : Nat} {v w : Fin ((k+2)+2)→R}
    (hv : ∀ i : Fin (k+2),v (Fin.castAdd 2 i)=0) :
    dot v w=score (fourthNormalPoint v) (fourthNormalPoint w) := by
  unfold dot
  rw [finSum_partition]
  have H : (fun i : Fin (k+2)=>v (Fin.castAdd 2 i)*w (Fin.castAdd 2 i))=fun _=>0 := by
    funext i
    rw [hv i,AwgnFieldToolkit.zero_mul]
  rw [H,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem fourth_nat_embedding_le {a b : Nat} (h : a≤b) : (a:R)≤(b:R) := by
  change ofRat (a:Rat) ≤ ofRat (b:Rat)
  exact (rat_le_iff (a:Rat) (b:Rat)).mpr (by exact_mod_cast h)

theorem fourth_count_real (k q : Nat) (hk : 1≤k)
    (H : ((k+2)-2)*((k+2)-3)≤2*q) : 4*((k:R)*(k:R)-(k:R))≤8*(q:R) := by
  have K : (k+2)-3=k-1 := by omega
  rw [Nat.add_sub_cancel,K] at H
  have G := fourth_nat_embedding_le H
  rw [natr_mul,natr_mul] at G
  have Eq : ((k-1:Nat):R)+1=(k:R) := by
    have E := natr_add (k-1) 1
    rw [Nat.sub_add_cancel hk] at E
    exact E.symm
  have J : (k:R)*((k:R)-1)≤2*(q:R) := by
    have E : ((k-1:Nat):R)=(k:R)-1 := by grind
    rwa [E] at G
  grind

/-- General fourth diagonal, bounded branch: every limiting normal
coordinate is finite, and there are k+2 antipodal pairs. -/
theorem general_fourth_convergent_scaled_midpoints {k : Nat} (hk : 1≤k)
    (x y : Nat→Fin (k+2)→Fin ((k+2)+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (v : Fin (k+2)→Fin ((k+2)+2)→R)
    (hv : ∀ i j,RealConverges (fun n=>T n*pairCenter (x n i) (y n i) j) (v i j))
    (ha : ∀ i j,RealConverges (fun n=>pairAxis (x n i) (y n i) j)
      (basisVec (Fin.castAdd 2 i) j))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ n,N≤n→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n)) := by
  have ortho := pair_limit_orthogonal x y T K hT hT0 hu cap v
    (fun j=>basisVec (Fin.castAdd 2 j)) hv ha
  have zero i j : v i (Fin.castAdd 2 j)=0 := by
    have Q := ortho i j
    rwa [basis_dot] at Q
  let I := List.ofFn (fun i : Fin (k+2)=>i)
  have NI : I.Nodup := AwgnFieldProjection.nodup_ofFn_injective _ (fun i j H=>show i=j from H)
  obtain ⟨P,PC,PD,PE,_,PG⟩ := planar_general_select (fun i=>fourthNormalPoint (v i)) I NI
  have HC : ((k+2)-2)*((k+2)-3) ≤ 2*P.length := by simpa [I] using PC
  have Q := fourth_count_real k P.length hk HC
  let c := fun n (i : Fin (k+2))=>pairCenter (x n i) (y n i)
  let f := fun n (e : Fin (k+2)×Fin (k+2))=>(T n*T n)*dot (c n e.1) (c n e.2)
  let g := fun (e : Fin (k+2)×Fin (k+2))=>dot (v e.1) (v e.2)
  have ℓ (e : Fin (k+2)×Fin (k+2)) : RealConverges (fun n=>f n e) (g e) := by
    have H := limit_dot (fun n j=>T n*c n e.1 j) (fun n j=>T n*c n e.2 j)
      (v e.1) (v e.2) (hv e.1) (hv e.2)
    have E : (fun n=>dot (fun j=>T n*c n e.1 j) (fun j=>T n*c n e.2 j))=fun n=>f n e := by
      funext n
      dsimp [f]
      rw [dot_scale_left_real,dot_scale_right_real]
      grind
    rwa [E] at H
  have G : 0≤(P.map g).foldr (·+·) 0 := by
    have E : g=(fun e : Fin (k+2)×Fin (k+2)=>score (fourthNormalPoint (v e.1))
      (fourthNormalPoint (v e.2))) := funext (fun e=>fourth_normal_point_score (zero e.1))
    rw [E]
    exact PG
  have L := limit_fixed_list_fold P f g (fun e _=>ℓ e)
  intro ε he
  obtain ⟨N,H⟩ := L (ε/8) (by grind)
  refine ⟨N,fun n hn=>?_⟩
  have J := H n hn
  have B := selected_centroid_edge_list_bound_paired_sites φ (T n*T n)
    (x n) (y n) hφ0 hφ1 P PD PE
  change 8*(P.length:R)+8*(P.map (f n)).foldr (·+·) 0≤_ at B
  grind

open AwgnBisection (strict_steps_ge_id)

/-- The uniform bounded branch, with no convergence hypothesis on the
rescaled midpoints. Canonical limiting axes are still assumed. -/
theorem general_fourth_bounded_scaled_midpoints {k : Nat} (hk : 1≤k)
    (x y : Nat→Fin (k+2)→Fin ((k+2)+2)→R) (T : Nat→R) (K B : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (hB : 0<B)
    (hb : ∀ n i k, -B≤T n*pairCenter (x n i) (y n i) k ∧ T n*pairCenter (x n i) (y n i) k≤B)
    (ha : ∀ j k, RealConverges (fun n=>pairAxis (x n j) (y n j) k)
      (basisVec (Fin.castAdd 2 j) k))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ n,N≤n→
      (4*((k:R)*(k:R)-(k:R)))-ε≤orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n)) := by
  classical
  intro ε he
  let F := fun n=>orderedTangentEnergy φ (T n*T n) (pairedSites (x n) (y n))
  by_cases h : ∃ N,∀ n,N≤n→(4*((k:R)*(k:R)-(k:R)))-ε≤F n
  · exact h
  · exfalso
    have J (N : Nat) : ∃ n,N≤n ∧ F n<(4*((k:R)*(k:R)-(k:R)))-ε := by
      by_cases Q : ∃ n,N≤n ∧ F n<(4*((k:R)*(k:R)-(k:R)))-ε
      · exact Q
      · apply False.elim
        apply h
        refine ⟨N,fun n hn=>?_⟩
        by_cases b : (4*((k:R)*(k:R)-(k:R)))-ε≤F n
        · exact b
        · exact False.elim (Q ⟨n,hn,by grind⟩)
    let s := fun n=>Classical.choose (J n)
    have ss n := (Classical.choose_spec (J n)).1
    have hbad n : F (s n)<(4*((k:R)*(k:R)-(k:R)))-ε := (Classical.choose_spec (J n)).2
    let w := fun n i k=>T (s n)*pairCenter (x (s n) i) (y (s n) i) k
    obtain ⟨p,hp,v,hv⟩ := box_array_subsequence w B hB (fun n i k=>hb (s n) i k)
    let q := fun n=>s (p n)
    have hq n : n≤q n := Nat.le_trans (strict_steps_ge_id p hp n) (ss (p n))
    have hdiv : DivergesPositively (fun n=>T (q n)) := by
      intro M
      obtain ⟨N,H⟩ := hT M
      exact ⟨N,fun n hn=>H _ (Nat.le_trans hn (hq n))⟩
    have ha' j k : RealConverges (fun n=>pairAxis (x (q n) j) (y (q n) j) k)
        (basisVec (Fin.castAdd 2 j) k) := by
      intro δ hd
      obtain ⟨N,H⟩ := ha j k δ hd
      exact ⟨N,fun n hn=>H _ (Nat.le_trans hn (hq n))⟩
    obtain ⟨N,H⟩ := general_fourth_convergent_scaled_midpoints hk
      (fun n=>x (q n)) (fun n=>y (q n)) (fun n=>T (q n)) K hdiv
      (fun n=>hT0 (q n)) (fun n=>hu (q n)) (fun n=>cap (q n))
      v hv ha' φ hφ0 hφ1 (ε/2) (by grind)
    have P := H N (Nat.le_refl _)
    change (4*((k:R)*(k:R)-(k:R)))-ε/2≤F (q N) at P
    have A := hbad (p N)
    change F (q N)<(4*((k:R)*(k:R)-(k:R)))-ε at A
    grind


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
