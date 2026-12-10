import AWGNPhysicalCanonicalReindex
import AWGNFourRayCrossClassification

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

def fourRayLabelOrder (i j k : Fin 3) (a : Fin 5) : Fin 5 :=
  if a=1 then ⟨i.val+1,by omega⟩ else if a=2 then ⟨j.val+1,by omega⟩
  else if a=3 then ⟨k.val+1,by omega⟩ else a

def fourRayLabelInverse (i j k : Fin 3) (a : Fin 5) : Fin 5 :=
  if a.val=i.val+1 then 1 else if a.val=j.val+1 then 2
  else if a.val=k.val+1 then 3 else a

theorem four_ray_label_order_inverse (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∀ a,fourRayLabelInverse i j k (fourRayLabelOrder i j k a)=a) ∧
    (∀ a,fourRayLabelOrder i j k (fourRayLabelInverse i j k a)=a) := by
  have D (a : Fin 3) : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases D i with E|E|E <;> subst i <;>
    rcases D j with E|E|E <;> subst j <;>
    rcases D k with E|E|E <;> subst k
  all_goals
    first
    | exact False.elim (hij rfl)
    | exact False.elim (hik rfl)
    | exact False.elim (hjk rfl)
    | decide

theorem normal_point_tail_invariant (p : Fin 5→Fin 5) (u : Fin (5+2)→R) :
    normalPoint (fun j=>u (appendIndexPermutation p j))=normalPoint u := by
  simp only [normalPoint,appendIndexPermutation,Fin.addCases_right]

theorem physical_four_heavy_prefix_from_limits
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 5,i.val<4→ω i=0)
    (hfin : ∀ t,w t 4=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin 5,i.val<4→∃ j,v i j≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t _).1,(hw t _).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  let zs := fun i : Fin 4=>normalPoint (v (Fin.castAdd 1 i))
  have positive (i : Fin 4) : 0<PlanarAux.score (zs i) (zs i) := by
    dsimp only [zs]
    rw [←normal_point_score (headv (Fin.castAdd 1 i))]
    have H := AwgnFieldProjection.dot_self_nonneg (v (Fin.castAdd 1 i))
    by_cases E : dot (v (Fin.castAdd 1 i)) (v (Fin.castAdd 1 i))=0
    · obtain ⟨j,hj⟩ := hnz (Fin.castAdd 1 i) i.isLt
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (i j : Fin 4) (ne : i≠j) : PlanarAux.score (zs i) (zs j)≤0 := by
    dsimp only [zs]
    rw [←normal_point_score (headv (Fin.castAdd 1 i))]
    have P := limit_mul _ _ _ _ (hwL (Fin.castAdd 1 i)) (hwL (Fin.castAdd 1 j))
    rw [hh _ i.isLt,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K
      (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv
      (fun E=>ne (Fin.ext (congrArg (fun r : Fin 5=>r.val) E))) P
  obtain ⟨i,j,k,ij,ik,jk,hA,hB,_,_⟩ := PlanarAux.four_nonacute_nonzero_are_cross zs positive cross
  let p := fourRayLabelOrder i j k
  let q := fourRayLabelInverse i j k
  have ⟨hp,hq⟩ := four_ray_label_order_inverse i j k ij ik jk
  have pfix : p 4=4 := by simp [p,fourRayLabelOrder]
  have preserve (a : Fin 5) (h : a.val<4) : (p a).val<4 := by
    have ne : p a≠p 4 := by
      intro E
      have T := (hp a).symm.trans ((congrArg q E).trans (hp 4))
      have F := congrArg Fin.val T
      change a.val=4 at F
      omega
    rw [pfix] at ne
    have H := (p a).isLt
    by_cases J : (p a).val<4
    · exact J
    · exact False.elim (ne (Fin.ext (by change (p a).val=4;omega)))
  let u := appendIndexPermutation (g:=2) p
  let qv := appendIndexPermutation (g:=2) q
  have invu := append_index_perm_inv (g:=2) p q hp
  have invv := append_index_perm_inv (g:=2) q p hq
  let xs := fun t a l=>x t (p a) (u l)
  let ys := fun t a l=>y t (p a) (u l)
  let v' := fun a l=>v (p a) (u l)
  have dp (a b : Fin (5+2)→R) := dot_reindexed_coords a b u qv invu invv
  have hu' t a :
      dot (xs t a) (xs t a)=1 ∧ dot (ys t a) (ys t a)=1 := by
    simpa only [xs,ys,dp] using hu t (p a)
  have cap' t a b (ne : a≠b) :
      (T t*T t)*dot (xs t a) (xs t b)≤K ∧ (T t*T t)*dot (xs t a) (ys t b)≤K ∧
      (T t*T t)*dot (ys t a) (xs t b)≤K ∧ (T t*T t)*dot (ys t a) (ys t b)≤K := by
    have P := cap t (p a) (p b) (fun H=>ne ((hp a).symm.trans ((congrArg q H).trans (hp b))))
    simpa only [xs,ys,dp] using P
  have axis' a l : RealConverges (fun t=>physicalAxis (xs t) (ys t) a l) (basisVec (Fin.castAdd 2 a) l) := by
    have L := ha (p a) (u l)
    have axEq : (basisVec (Fin.castAdd 2 (p a)) : Fin (5+2)→R) (u l)=basisVec (Fin.castAdd 2 a) l :=
      canonical_axis_under_reindex p q hp a l
    rwa [axEq] at L
  have pn a : normalPoint (v' a)=normalPoint (v (p a)) := normal_point_tail_invariant p _
  have pf0 : p 0=Fin.castAdd 1 (0:Fin 4) := by
    simp [p,fourRayLabelOrder,show (0:Fin 5)≠1 by decide,
      show (0:Fin 5)≠2 by decide,show (0:Fin 5)≠3 by decide]
  have pf1 : p 1=Fin.castAdd 1 i.succ := by
    change fourRayLabelOrder i j k 1=_
    unfold fourRayLabelOrder
    rw [ite_eq_left rfl]
    rfl
  have pf2 : p 2=Fin.castAdd 1 j.succ := by
    change fourRayLabelOrder i j k 2=_
    unfold fourRayLabelOrder
    rw [ite_eq_right (show (2:Fin 5)≠1 by decide),ite_eq_left rfl]
    rfl
  have pf3 : p 3=Fin.castAdd 1 k.succ := by
    change fourRayLabelOrder i j k 3=_
    unfold fourRayLabelOrder
    rw [ite_eq_right (show (3:Fin 5)≠1 by decide),ite_eq_right (show (3:Fin 5)≠2 by decide),ite_eq_left rfl]
    rfl
  have hA' : PlanarAux.OppositePlanarRays (normalPoint (v' 0)) (normalPoint (v' 1)) := by
    rw [pn,pn,pf0,pf1]
    exact hA
  have hB' : PlanarAux.OppositePlanarRays (normalPoint (v' 2)) (normalPoint (v' 3)) := by
    rw [pn,pn,pf2,pf3]
    exact hB
  have n' a (h : a.val<4) : ∃ l,v' a l≠0 := by
    obtain ⟨j,hj⟩ := hnz (p a) (preserve a h)
    refine ⟨qv j,?_⟩
    change v (p a) (u (qv j))≠0
    have P : u (qv j)=j := invv j
    rwa [P]
  have low := physical_four_ray_labelled_opposites_from_limits xs ys T K B (fun t a=>w t (p a))
    (fun a=>ω (p a)) hT ht hk (fun t a=>hw t (p a)) (fun a=>hwL (p a))
    (fun i=>hh _ (preserve _ (by have I:=i.isLt;change i.val<4;omega)))
    (fun i=>hh _ (preserve _ (by have I:=i.isLt;change 2+i.val<4;omega)))
    (fun t=>by rw [pfix];exact hfin t) hu' cap' v'
    (fun a l=>hraw (p a) (u l)) (fun a l=>hv (p a) (u l)) axis'
    (fun i=>n' _ (by have I:=i.isLt;change i.val<4;omega))
    (fun i=>n' _ (by have I:=i.isLt;change 2+i.val<4;omega)) hA' hB' φ hφ0 hφ1
  intro ε he
  obtain ⟨N,H⟩ := low ε he
  refine ⟨N,fun t ht=>?_⟩
  have E := H t ht
  have Eq := paired_energy_reindex (x t) (y t) φ (T t*T t) p q hp hq
  change orderedTangentEnergy φ (T t*T t) (pairedSites (xs t) (ys t))=
     orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) at Eq
  rwa [Eq] at E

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
