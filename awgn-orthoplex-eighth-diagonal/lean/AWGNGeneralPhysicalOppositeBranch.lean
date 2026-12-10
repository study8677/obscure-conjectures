import AWGNOppositeNormalProjection
import AWGNPhysicalSingleResidual
import AWGNNormalFrameLimits
import AWGNGeneralPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum finSum_scale CoordinateIndependent
  dot_comm dot_coordinates finSum_nonneg finSum_partition finSum_succ finSum_zero_size)
open PlanarAux (score)
def arbitraryOppositePoint {m : Nat} (v : Fin (m+2)→R) : PlanarAux.Point :=
  ⟨v (Fin.natAdd m (0:Fin 2)),v (Fin.natAdd m (1:Fin 2))⟩

theorem arbitrary_opposite_point_score {m : Nat} {v w : Fin (m+2)→R}
    (hv : ∀ i : Fin m,v (Fin.castAdd 2 i)=0) :
    dot v w=score (arbitraryOppositePoint v) (arbitraryOppositePoint w) := by
  unfold dot
  rw [finSum_partition]
  have H : (fun i : Fin m=>v (Fin.castAdd 2 i)*w (Fin.castAdd 2 i))=fun _=>0 := by
    funext i
    rw [hv i,AwgnFieldToolkit.zero_mul]
  rw [H,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem general_physical_two_opposite_closed_from_limits {k : Nat} (hk₁ : 1≤k)
    (x y : Nat→Fin (2+k)→Fin ((2+k)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (2+k)→R) (ω : Fin (2+k)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 2,ω (generalOppositeAnchor i)=0)
    (hfin : ∀ t r,w t (generalOppositeResidual r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (2+k)→Fin ((2+k)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hind : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (hhead : ∀ t,TrivialKernel (normalHead (physicalAxis (x t) (y t))))
    (hnz : ∀ i : Fin 2,∃ j,v (generalOppositeAnchor i) j≠0)
    (hop : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (generalOppositeAnchor 0)))
      (arbitraryOppositePoint (v (generalOppositeAnchor 1))))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  let V := fun t=>physicalAxis (x t) (y t)
  let N := fun t=>siteProfile (X t)
  let s := fun t=>(1:R)/T t
  let C : R := K+1
  let Y := fun t (i : Fin 2)=>orthogonalResidual (V t) (hind t) (X t (generalOppositeAnchor i))
  let Z := fun t=>C*s t*s t*finSum (fun i=>N t i*N t i)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have proj := mixed_scale_projection_convergence V X w v hind ha hv canon
  have hshr := scaled_site_profile_near_zero x y T ht hT hraw
  have hZ : RealConverges Z 0 := by
    have P := limit_finSum (fun t i=>(s t*N t i)*(s t*N t i)) (fun _=>(0:R)*0)
       (fun i=>limit_mul _ _ _ _ (hshr i) (hshr i))
    have Q := limit_mul _ _ _ _ (limit_const C) P
    simp only [AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero] at Q
    have E : (fun t=>C*finSum (fun i=>(s t*N t i)*(s t*N t i)))=Z := by
      funext t
      have F : (fun i=>(s t*N t i)*(s t*N t i))=(fun i=>(s t*s t)*(N t i*N t i)) := by
        funext i
        grind
      rw [F,AwgnFieldProjection.finSum_scale]
      dsimp [Z]
      grind
    rwa [E] at Q
  obtain ⟨J₀,H₀⟩ := hZ (1/2) (by grind)
  have zsmall t (H : J₀≤t) : Z t≤1/2 := by
    have P := (H₀ t H).1
    grind
  have n0 t i : 0≤N t i := by have H := site_profile_ge_one (X t) i;grind
  have WN i : RealConverges (fun t=>w t (generalOppositeAnchor i)*N t (generalOppositeAnchor i))
      (coordSize (v (generalOppositeAnchor i))) := by
    have P := weighted_site_profile_limit X (fun t=>w t (generalOppositeAnchor i)) (ω (generalOppositeAnchor i))
      (v (generalOppositeAnchor i)) (generalOppositeAnchor i)
      (fun t=>AwgnFieldToolkit.le_of_lt (hw t _).1) (hwL _) (hv _)
    rw [hh i,AwgnFieldToolkit.zero_add] at P
    exact P
  let A₀ := arbitraryOppositePoint (v (generalOppositeAnchor 0))
  let B₀ := arbitraryOppositePoint (v (generalOppositeAnchor 1))
  let p := A₀.x
  let q := A₀.y
  let D := p*p+q*q
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  have squareFacts (r : R) : 0≤r*r ∧ (r≠0→0<r*r) := by
    by_cases P : 0<r
    · have G := AwgnFieldToolkit.mul_pos P P
      constructor <;> grind
    · by_cases Q : r=0
      · subst r
        constructor <;> grind
      · have H : 0< -r := by grind
        have G := AwgnFieldToolkit.mul_pos H H
        constructor <;> grind
  have pqd : 0<D := by
    have ⟨H,Hp⟩ := squareFacts p
    have ⟨G,Gp⟩ := squareFacts q
    by_cases Q : 0<D
    · exact Q
    · have p0 : p=0 := by dsimp [D] at Q;grind
      have q0 : q=0 := by dsimp [D] at Q;grind
      obtain ⟨j,hj⟩ := hnz 0
      exfalso
      apply hj
      refine Fin.addCases (fun i=>headv _ i) (fun i=>?_) j
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · exact p0
      · exact q0
  have opp : p*B₀.x+q*B₀.y<0 := by
    obtain ⟨P,Q,hP,hQ,hx,hy⟩ := hop
    change P*p+Q*B₀.x=0 at hx
    change P*q+Q*B₀.y=0 at hy
    have S : Q*(p*B₀.x+q*B₀.y)= -P*D := by dsimp [D];grind
    have H := AwgnFieldToolkit.mul_pos hP pqd
    by_cases E : p*B₀.x+q*B₀.y<0
    · exact E
    · have G := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hQ) (show 0≤p*B₀.x+q*B₀.y by grind)
      grind
  let h := fun t (i : Fin 2)=>oppositeHorizontal p q (Y t i)
  have hline i : RealConverges (fun t=>w t (generalOppositeAnchor i)*h t i)
      (p*(arbitraryOppositePoint (v (generalOppositeAnchor i))).x+q*(arbitraryOppositePoint (v (generalOppositeAnchor i))).y) := by
    have E := limit_add _ _ _ _
      (limit_mul _ _ _ _ (limit_const p) (proj (generalOppositeAnchor i) (Fin.natAdd (2+k) (0:Fin 2))))
      (limit_mul _ _ _ _ (limit_const q) (proj (generalOppositeAnchor i) (Fin.natAdd (2+k) (1:Fin 2))))
    have F : (fun t=>p*(w t (generalOppositeAnchor i)*Y t i (Fin.natAdd (2+k) (0:Fin 2)))+
       q*(w t (generalOppositeAnchor i)*Y t i (Fin.natAdd (2+k) (1:Fin 2)))) =
       (fun t=>w t (generalOppositeAnchor i)*h t i) := by
      funext t
      dsimp [h,oppositeHorizontal,normalTail]
      grind
    rw [F] at E
    exact E
  obtain ⟨J₁,α,LA,hα,hm,hLA,bal,cancel,lbudget⟩ := opposite_convex_weights_common_tail
    (fun t=>h (t+J₀)) (fun t i=>w (t+J₀) (generalOppositeAnchor i))
    (fun t i=>N (t+J₀) (generalOppositeAnchor i)) (fun t=>s (t+J₀)) C
    (fun t i=>n0 (t+J₀) _) (fun t=>AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht (t+J₀))))
    (by dsimp [C];grind) D (p*B₀.x+q*B₀.y) pqd opp
    (convergence_after_common_tail _ _ (hline 0) J₀)
    (convergence_after_common_tail _ _ (hline 1) J₀)
    (fun i=>coordSize (v (generalOppositeAnchor i)))
    (fun i=>convergence_after_common_tail _ _ (WN i) J₀)
    (fun i=>site_l1_positive_of_nonzero _ (hnz i))
    (fun i=>convergence_after_common_tail _ _ (hshr (generalOppositeAnchor i)) J₀)
  let τ := fun t : Nat=>(t+J₁)+J₀
  have sh (b : Nat→R) (b0 : R) (hb : RealConverges b b0) : RealConverges (fun t=>b (τ t)) b0 :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ hb J₀) J₁
  have finiteX r j : RealConverges (fun t=>X t (generalOppositeResidual r) j) (v (generalOppositeResidual r) j) := by
    have P := hv (generalOppositeResidual r) j
    have H : (fun t=>w t (generalOppositeResidual r)*X t (generalOppositeResidual r) j)=
        fun t=>X t (generalOppositeResidual r) j := by
      funext t
      rw [hfin t r]
      grind
    rwa [H] at P
  have hfinN r : RealConverges (fun t=>N t (generalOppositeResidual r)) (1+coordSize (v (generalOppositeResidual r))) :=
    limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (finiteX r))
  have hF := finite_receiver_product_budget_limit (a:=2) (f:=k)
    (fun t=>N (τ t)) (fun t=>s (τ t)) α (fun r=>1+coordSize (v (generalOppositeResidual r))) C
    (fun t=>AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht (τ t))))
    (fun t=>n0 (τ t)) hα hm (fun i=>sh _ _ (hshr i)) (fun r=>sh _ _ (hfinN r))
  have cross (i j : Fin (2+k)) (ne : i≠j) (z : ω i=0) :
      score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v j))≤0 := by
    rw [←arbitrary_opposite_point_score (headv i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL j)
    rw [z,AwgnFieldToolkit.zero_mul] at P
    have cp t k l (n : k≠l) : dot (X t k) (X t l)≤K := by
      obtain ⟨A,B,C,D⟩ := cap t k l n
      have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
      change 0≤K-dot (X t k) (X t l) at F
      grind
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv ne P
  have anchor_ne (i : Fin 2) (j : Fin k) : generalOppositeAnchor i≠generalOppositeResidual j := by
    intro H
    have B := congrArg Fin.val H
    change i.val=2+j.val at B
    omega
  have pol r : oppositeHorizontal p q (v (generalOppositeResidual r))=0 :=
    planar_opposite_finite_polar A₀ B₀ (arbitraryOppositePoint (v (generalOppositeResidual r))) hop
      (cross _ _ (anchor_ne 0 r) (hh 0)) (cross _ _ (anchor_ne 1 r) (hh 1))
  let W₀ := (fun j : Fin ((2+k)+2)=>Fin.addCases (motive:=fun _=>R)
    (fun _ : Fin (2+k)=>0) (oppositePerpTail p q) j)
  let W := fun t=>normalGraph (V t) (hhead t) (oppositePerpTail p q)
  let vr := fun (r : Fin k)=>oppositeVertical p q (v (generalOppositeResidual r))
  have rep r : v (generalOppositeResidual r)=(fun j=>vr r*W₀ j) := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp [W₀,headv,AwgnFieldToolkit.mul_zero]
    · simpa only [W₀,Fin.addCases_right,vr,normalTail] using
        congrFun (opposite_tail_coordinate_identity p q pqd _ (pol r)) i
  have W2 : dot W₀ W₀=D := by
    unfold dot
    rw [finSum_partition]
    simp only [W₀,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (-q)*(-q)+p*p=D
    dsimp [D]
    grind
  have res r j : RealConverges (fun t=>dot (X t (generalOppositeResidual r)) (X t (generalOppositeResidual j)))
      (D*(vr r*vr j)) := by
    have H := limit_dot _ _ _ _ (finiteX r) (finiteX j)
    have E : dot (v (generalOppositeResidual r)) (v (generalOppositeResidual j))=D*(vr r*vr j) := by
      calc
        _ = dot (fun k=>vr r*W₀ k) (fun k=>vr j*W₀ k) := by rw [←rep r,←rep j]
        _ = _ := by rw [dot_scale_left_real,dot_scale_right_real,W2];grind
    rwa [E] at H
  let A := fun t=>coordinates (fun i=>X (τ t) (generalOppositeAnchor i)) (α t)
  let P := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (A t)
  let Rr := fun t (r : Fin k)=>orthogonalResidual (V t) (hind t) (X t (generalOppositeResidual r))
  let ζ := fun t=>oppositeVertical p q (P t)*D
  let z := fun t r=>dot (W (τ t)) (Rr (τ t) r)/D
  have zL r : RealConverges (fun t=>z t r) (vr r) := by
    have H := normal_graph_tends_fixed_tail V ha hhead (oppositePerpTail p q)
    have E j : RealConverges (fun t=>Rr t r j) (v (generalOppositeResidual r) j) := by
      have B := proj (generalOppositeResidual r) j
      have F : (fun t=>w t (generalOppositeResidual r)*Rr t r j)=(fun t=>Rr t r j) := by
        funext t;rw [hfin t r];grind
      rwa [F] at B
    have C := limit_dot _ _ _ _ H E
    have J : dot W₀ (v (generalOppositeResidual r))=vr r*D := by
      rw [rep r,dot_scale_right_real,W2]
    rw [J] at C
    have F := limit_mul _ _ _ _ (sh _ _ C) (limit_const (1/D))
    have Eq : (fun t=>dot (W (τ t)) (Rr (τ t) r)*(1/D))=(fun t=>z t r) := by
      funext t
      dsimp [z]
      grind
    have Kk : vr r*D*(1/D)=vr r := by
      have L := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show D≠0 by grind)
      grind
    rwa [Eq,Kk] at F
  have Pr t : P t=(fun j=>oppositeVertical p q (P t)*W (τ t) j) := by
    apply opposite_normal_plane_identity (V (τ t)) (hhead (τ t)) p q pqd (P t)
      (orthogonal_residual_spec _ _ _)
    have G := weighted_projection_residual_commute (V (τ t)) (hind (τ t))
      (fun i=>X (τ t) (generalOppositeAnchor i)) (α t)
    change P t=coordinates (Y (τ t)) (α t) at G
    rw [G,opposite_horizontal_of_coordinates]
    exact cancel t
  have scoreP t r : dot (P t) (Rr (τ t) r)=ζ t*z t r := by
    have E := AwgnFieldToolkit.div_mul_cancel (a:=dot (W (τ t)) (Rr (τ t) r))
      (show D≠0 by grind)
    calc
      _ = dot (fun j=>oppositeVertical p q (P t)*W (τ t) j) (Rr (τ t) r) :=
        congrArg (fun u=>dot u (Rr (τ t) r)) (Pr t)
      _ = _ := by rw [dot_scale_left_real];dsimp [ζ,z];grind
  let Ps := fun t=>2*C*finSum (fun i=>α t i*N (τ t) (generalOppositeAnchor i))
  let Qs := fun t r=>C*N (τ t) (generalOppositeResidual r)
  let SF := fun t=>finSum (fun j : Fin k=>N (τ t) (generalOppositeResidual j)*N (τ t) (generalOppositeResidual j))
  let av := fun t=>Ps t*s (τ t)*s (τ t)*LA t
  let bv := fun t r=>Ps t*Qs t r*s (τ t)*s (τ t)*SF t
  have c0 : 0≤C := by dsimp [C];grind
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have ps0 t : 0≤Ps t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (by grind) c0)
    (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα t i) (n0 (τ t) _)))
  have qs0 t r : 0≤Qs t r := AwgnFieldToolkit.mul_nonneg c0 (n0 (τ t) _)
  have sf0 t : 0≤SF t := finSum_nonneg _ (fun _=>AwgnFieldToolkit.mul_nonneg (n0 (τ t) _) (n0 (τ t) _))
  have av0 t : 0≤av t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (ps0 t) (sp (τ t))) (sp (τ t))) (hLA t)
  have bv0 t r : 0≤bv t r := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (ps0 t) (qs0 t r)) (sp (τ t))) (sp (τ t))) (sf0 t)
  have ucap t r : dot (A t) (X (τ t) (generalOppositeResidual r))≤K := by
    change dot (coordinates (fun i=>X (τ t) (generalOppositeAnchor i)) (α t)) (X (τ t) (generalOppositeResidual r))≤K
    rw [dot_comm,dot_coordinates]
    have J i : dot (X (τ t) (generalOppositeResidual r)) (X (τ t) (generalOppositeAnchor i))≤K := by
      obtain ⟨a,b,c,d⟩ := cap (τ t) _ _ (Ne.symm (anchor_ne i r))
      have E := (physical_pair_sharp_box (x (τ t)) (y (τ t)) (T (τ t)) K a b c d).1
      change 0≤K-dot (X (τ t) (generalOppositeResidual r)) (X (τ t) (generalOppositeAnchor i)) at E
      grind
    have H := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (X (τ t) (generalOppositeResidual r)) (X (τ t) (generalOppositeAnchor i))) (fun i=>K*α t i)
      (fun i=>by have E:=AwgnFieldToolkit.mul_le_mul_of_nonneg_right (J i) (hα t i);grind)
    rw [finSum_scale,hm t] at H
    grind
  have err t r : realAbs (dot (A t) (X (τ t) (generalOppositeResidual r))-ζ t*z t r)≤
      av t*(K-dot (A t) (X (τ t) (generalOppositeResidual r)))+bv t r := by
    have H := physical_single_residual_budget (a:=2) (f:=k) (x (τ t)) (y (τ t)) (T (τ t)) K (s (τ t)) (LA t)
      (ht (τ t)) hk rfl (hu (τ t)) (cap (τ t)) (α t) (hα t) (hm t) r (hind (τ t)) (bal t)
      (zsmall (τ t) (by dsimp [τ];omega))
    change realAbs (dot (A t) (X (τ t) (generalOppositeResidual r))-dot (P t) (Rr (τ t) r))≤_ at H
    rwa [scoreP] at H
  have low := general_opposite_mixed_scalar_transfer hk₁ (fun t=>x (τ t)) (fun t=>y (τ t)) (fun t=>T (τ t))
    α hα hm ζ z vr K D pqd av bv zL lbudget hF av0 bv0 φ hφ0 hφ1
    ucap err (fun r j=>sh _ _ (res r j))
  intro ε hε
  obtain ⟨M,H⟩ := low ε hε
  refine ⟨M+J₁+J₀,fun t ht=>?_⟩
  let tn := t-(J₁+J₀)
  have tz : M≤tn := by dsimp [tn];omega
  have eq : τ tn=t := by dsimp [τ,tn];omega
  have Pp := H tn tz
  rwa [eq] at Pp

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
