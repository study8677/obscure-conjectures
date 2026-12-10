import AWGNOppositeOwnedReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum finSum_scale CoordinateIndependent
  dot_comm dot_coordinates finSum_nonneg finSum_partition finSum_succ finSum_zero_size)
open PlanarAux (score)

/-- Geometry of two opposite heavy rays in an arbitrary actual unit-frame
normal plane. The abstract family consists of block centers, not sites. -/
theorem weighted_opposite_normal_scalar_geometry {m k : Nat}
    (E : Nat→Fin m→Fin (m+2)→R)
    (hind : ∀ t,CoordinateIndependent (E t))
    (hhead : ∀ t,TrivialKernel (normalHead (E t)))
    (ha : ∀ i j,RealConverges (fun t=>E t i j) (basisVec (Fin.castAdd 2 i) j))
    (X : Nat→Fin (2+k)→Fin (m+2)→R)
    (w N : Nat→Fin (2+k)→R) (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i)
    (s0 : ∀ t,0≤s t) (C0 : 0≤C)
    (v : Fin (2+k)→Fin (m+2)→R)
    (headv : ∀ i (j : Fin m),v i (Fin.castAdd 2 j)=0)
    (proj : ∀ i j,RealConverges (fun t=>w t i*orthogonalResidual (E t) (hind t) (X t i) j) (v i j))
    (hf : ∀ t i,w t (generalOppositeResidual i)=1)
    (finiteX : ∀ i j,RealConverges (fun t=>X t (generalOppositeResidual i) j) (v (generalOppositeResidual i) j))
    (hshr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (mass : Fin 2→R) (mp : ∀ i,0<mass i)
    (WN : ∀ i : Fin 2,RealConverges (fun t=>w t (generalOppositeAnchor i)*N t (generalOppositeAnchor i))
      (mass i))
    (hnz : ∀ i : Fin 2,∃ j,v (generalOppositeAnchor i) j≠0)
    (hop : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (generalOppositeAnchor 0)))
      (arbitraryOppositePoint (v (generalOppositeAnchor 1))))
    (cross : ∀ (i : Fin 2) (j : Fin k),
      score (arbitraryOppositePoint (v (generalOppositeAnchor i)))
        (arbitraryOppositePoint (v (generalOppositeResidual j)))≤0) :
    ∃ J : Nat, ∃ (α : Nat→Fin 2→R) (LA : Nat→R) (ζ : Nat→R) (z : Nat→Fin k→R) (vr : Fin k→R) (D : R),
      0<D ∧ (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (t+J) (generalOppositeAnchor i)≤LA t*α t i) ∧
      RealConverges (fun t=>2*C*finSum (fun i=>α t i*N (t+J) (generalOppositeAnchor i)) *
        s (t+J)*s (t+J)*LA t) 0 ∧
      (∀ i,RealConverges (fun t=>z t i) (vr i)) ∧
      (∀ i j,RealConverges (fun t=>dot (X (t+J) (generalOppositeResidual i))
        (X (t+J) (generalOppositeResidual j))) (D*(vr i*vr j))) ∧
      (∀ t i,
        dot (orthogonalResidual (E (t+J)) (hind (t+J))
          (coordinates (fun j=>X (t+J) (generalOppositeAnchor j)) (α t)))
          (orthogonalResidual (E (t+J)) (hind (t+J)) (X (t+J) (generalOppositeResidual i)))=
        ζ t*z t i) := by
  let Y := fun t (i : Fin 2)=>orthogonalResidual (E t) (hind t) (X t (generalOppositeAnchor i))
  let A₀ := arbitraryOppositePoint (v (generalOppositeAnchor 0))
  let B₀ := arbitraryOppositePoint (v (generalOppositeAnchor 1))
  let p := A₀.x
  let q := A₀.y
  let D := p*p+q*q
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
      (limit_mul _ _ _ _ (limit_const p) (proj (generalOppositeAnchor i) (Fin.natAdd m (0:Fin 2))))
      (limit_mul _ _ _ _ (limit_const q) (proj (generalOppositeAnchor i) (Fin.natAdd m (1:Fin 2))))
    have F : (fun t=>p*(w t (generalOppositeAnchor i)*Y t i (Fin.natAdd m (0:Fin 2)))+
       q*(w t (generalOppositeAnchor i)*Y t i (Fin.natAdd m (1:Fin 2)))) =
       (fun t=>w t (generalOppositeAnchor i)*h t i) := by
      funext t
      dsimp [h,oppositeHorizontal,normalTail]
      grind
    rw [F] at E
    exact E

  obtain ⟨J,α,LA,hα,hm,hLA,bal,cancel,lbudget⟩ := opposite_convex_weights_common_tail
    h (fun t i=>w t (generalOppositeAnchor i))
    (fun t i=>N t (generalOppositeAnchor i)) s C
    (fun t i=>n0 t _) s0 C0 D (p*B₀.x+q*B₀.y) pqd opp (hline 0) (hline 1)
    mass WN mp (fun i=>hshr _)
  let τ := fun t : Nat=>t+J
  have sh (b : Nat→R) (b0 : R) (hb : RealConverges b b0) : RealConverges (fun t=>b (τ t)) b0 :=
    convergence_after_common_tail _ _ hb J
  have pol r : oppositeHorizontal p q (v (generalOppositeResidual r))=0 :=
    planar_opposite_finite_polar A₀ B₀ (arbitraryOppositePoint (v (generalOppositeResidual r))) hop
      (cross 0 r) (cross 1 r)
  let W₀ := (fun j : Fin (m+2)=>Fin.addCases (motive:=fun _=>R)
    (fun _ : Fin m=>0) (oppositePerpTail p q) j)
  let W := fun t=>normalGraph (E t) (hhead t) (oppositePerpTail p q)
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
  let P := fun t=>orthogonalResidual (E (τ t)) (hind (τ t)) (A t)
  let Rr := fun t (r : Fin k)=>orthogonalResidual (E t) (hind t) (X t (generalOppositeResidual r))
  let ζ := fun t=>oppositeVertical p q (P t)*D
  let z := fun t r=>dot (W (τ t)) (Rr (τ t) r)/D
  have zL r : RealConverges (fun t=>z t r) (vr r) := by
    have H := normal_graph_tends_fixed_tail E ha hhead (oppositePerpTail p q)
    have E j : RealConverges (fun t=>Rr t r j) (v (generalOppositeResidual r) j) := by
      have B := proj (generalOppositeResidual r) j
      have F : (fun t=>w t (generalOppositeResidual r)*Rr t r j)=(fun t=>Rr t r j) := by
        funext t;rw [hf t r];grind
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
    apply opposite_normal_plane_identity (E (τ t)) (hhead (τ t)) p q pqd (P t)
      (orthogonal_residual_spec _ _ _)
    have G := weighted_projection_residual_commute (E (τ t)) (hind (τ t))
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

  exact ⟨J,α,LA,ζ,z,vr,D,pqd,hα,hm,hLA,bal,lbudget,zL,
    fun i j=>sh _ _ (res i j),scoreP⟩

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
