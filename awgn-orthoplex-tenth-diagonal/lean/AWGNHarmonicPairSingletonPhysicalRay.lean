import AWGNHarmonicPairSingletonRay
import AWGNArityIndependentConvexWeights
import AWGNTriangleSingletonReferenceBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)

set_option maxHeartbeats 2600000 in
theorem harmonic_pair_singleton_physical_ray {n : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (A : Nat→Fin 2→Fin (n+3)→R) (B E : Nat→Fin (n+3)→R)
    (an : ∀ t i k,dot (W t k) (A t i)=0)
    (bn : ∀ t k,dot (W t k) (B t)=0) (en : ∀ t k,dot (W t k) (E t)=0)
    (α : Nat→Fin 2→R) (u w z : Nat→R)
    (a b e m : Fin (n+3)→R) (c : R)
    (wp : ∀ t,0<w t) (zp : ∀ t,0<z t) (up : ∀ t,0<u t)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ i,∃ N,∀ t,N≤t→0≤u t/(w t*α t i) ∧ u t/(w t*α t i)≤2)
    (aL : ∀ j,RealConverges (fun t=>u t*(A t 0 j-A t 1 j)) (a j))
    (bL : ∀ j,RealConverges (fun t=>z t*B t j) (b j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (mL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (m j))
    (na : ∀ j,dot (W0 j) a=0) (nb : ∀ j,dot (W0 j) b=0) (ne : ∀ j,dot (W0 j) e=0)
    (ind : CoordinateIndependent (Fin.cases b (Fin.cases a (fun _ : Fin 1=>e))))
    (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu amp : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/z (t+J)) c ∧
      (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*lam t*α (t+J) i) ∧
      ∀ t j,coordinates (A (t+J)) (Θ t) j+mu t*B (t+J) j=amp t*E (t+J) j := by
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  let V := fun t i=>Rot.run (W t i)
  let X := fun t i=>Rot.run (A t i)
  let Y := fun t=>Rot.run (B t)
  let Z := fun t=>Rot.run (E t)
  have VL i j : RealConverges (fun t=>V t i j) (basisVec (Fin.castAdd 3 i) j) := by
    rw [←rot i]
    exact Rot.preserves_limits _ _ (WL i) j
  obtain ⟨J,heads⟩ := normal_head_eventually_trivial V VL
  let ta := fun t i=>normalTail (X t i)
  let tb := fun t=>normalTail (Y t)
  let te := fun t=>normalTail (Z t)
  let a' := normalTail (Rot.run a)
  let b' := normalTail (Rot.run b)
  let e' := normalTail (Rot.run e)
  let m' := normalTail (Rot.run m)
  have Ta j : RealConverges (fun t=>u t*(ta t 0 j-ta t 1 j)) (a' j) := by
    have H := Rot.preserves_limits _ _ aL (Fin.natAdd n j)
    have F t : Rot.run (fun l=>A t 0 l-A t 1 l)=
        (fun l=>Rot.run (A t 0) l-Rot.run (A t 1) l) := by
      have L : (fun l=>A t 0 l-A t 1 l)=vectorMix (A t 0) (A t 1) 1 (-1) := by
        funext l;unfold vectorMix;grind only
      rw [L,Rot.mix_preserve]
      funext l
      unfold vectorMix
      grind only
    simpa only [ta,X,a',normalTail,fixed_orthogonal_map_scale,F] using H
  have Tb j : RealConverges (fun t=>z t*tb t j) (b' j) := by
    have H := Rot.preserves_limits _ _ bL (Fin.natAdd n j)
    simpa only [tb,Y,b',normalTail,fixed_orthogonal_map_scale] using H
  have Te j : RealConverges (fun t=>te t j) (e' j) := Rot.preserves_limits _ _ eL (Fin.natAdd n j)
  have Tm j : RealConverges (fun t=>w t*coordinates (ta t) (α t) j) (m' j) := by
    have H := Rot.preserves_limits _ _ mL (Fin.natAdd n j)
    have F t : Rot.run (fun l=>w t*coordinates (A t) (α t) l) (Fin.natAdd n j)=
        w t*coordinates (ta t) (α t) j := by
      rw [fixed_orthogonal_map_scale,fixed_orthogonal_map_coordinates]
      rfl
    simpa only [m',normalTail,F] using H
  let refs : Fin 3→Fin (n+3)→R := Fin.cases b (Fin.cases a (fun _ : Fin 1=>e))
  have nor : ∀ i j,dot (W0 j) (refs i)=0 := fun i=>Fin.cases nb (fun i=>Fin.cases na (fun _=>ne) i) i
  have ind' : CoordinateIndependent (Fin.cases b' (Fin.cases a' (fun _ : Fin 1=>e'))) := by
    have H := normal_tail_compresses_independence W0 Rot rot refs ind nor
    have E : (fun i=>normalTail (Rot.run (refs i)))=Fin.cases b' (Fin.cases a' (fun _ : Fin 1=>e')) :=
      funext (fun i=>Fin.cases rfl (fun i=>Fin.cases rfl (fun _=>rfl) i) i)
    rwa [E] at H
  have opp' j : m' j= -(c*b' j) := by
    have E : m=(fun j=>(-c)*b j) := funext (fun j=>by rw [opp];grind only)
    unfold m' b'
    rw [E,fixed_orthogonal_map_scale]
    unfold normalTail
    grind only
  obtain ⟨K,θ,r,η,rp,rL,θsum,box,fit⟩ := harmonic_pair_singleton_moving_ray
    ta tb te α u w z a' b' e' m' c wp zp up ap am room Ta Tb Te Tm ind' cp opp'
  let T := J+K
  let s := fun t=>t+J
  have eq t : s t+K=t+T := Nat.add_assoc ..
  let β := fun t=>θ (s t)
  let ρ := fun t=>r (s t)
  let total := fun t=>finSum (β t)+ρ t
  let Θ := fun t i=>β t i/total t
  let lam := fun t=>finSum (β t)/total t
  let mu := fun t=>ρ t/total t
  have rate : RealConverges (fun t=>w (t+T)*ρ t/z (t+T)) c := by
    have H := convergence_after_common_tail _ _ rL J
    change RealConverges (fun t=>w (s t+K)*ρ t/z (s t+K)) c at H
    rwa [show (fun t=>w (s t+K)*ρ t/z (s t+K))=_ from funext (fun t=>by rw [eq])] at H
  have bsum : RealConverges (fun t=>finSum (β t)) 1 := by
    rw [show (fun t=>finSum (β t))=(fun _=>1) from funext (fun t=>θsum (s t))]
    exact limit_const 1
  obtain ⟨pos,mass,dom,limit⟩ := arity_independent_adjusted_convex_weights (fun t=>α (t+T)) β
    (fun t=>w (t+T)) (fun t=>z (t+T)) ρ c (fun _=>ap _) (fun _=>am _) (fun _=>rp _) rate
    (fun t i=>by have H:=box (s t) i;rw [eq] at H;exact H) bsum
  refine ⟨T,Θ,lam,mu,fun t=>η (s t)/total t,fun t=>(pos t).2,limit,mass,dom,fun t j=>?_⟩
  let M := fun l=>coordinates (X (t+T)) (β t) l+ρ t*Y (t+T) l
  let Rv := fun l=>η (s t)*Z (t+T) l
  have MN k : dot (V (t+T) k) M=0 := by
    change dot (V (t+T) k) (fun l=>coordinates (X (t+T)) (β t) l+ρ t*Y (t+T) l)=0
    rw [dot_comm (V (t+T) k),dot_add_left_real,dot_scale_left_real,
      dot_comm (coordinates (X (t+T)) (β t)) (V (t+T) k),AwgnFieldProjection.dot_coordinates]
    have bx : dot (Y (t+T)) (V (t+T) k)=0 := by dsimp [Y,V];rw [Rot.dot_preserve,dot_comm,bn]
    have ax i : dot (V (t+T) k) (X (t+T) i)=0 := by dsimp [V,X];rw [Rot.dot_preserve,an]
    simp only [ax,bx,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  have RN k : dot (V (t+T) k) Rv=0 := by
    dsimp [Rv]
    rw [dot_scale_right_real]
    dsimp [V,Z]
    rw [Rot.dot_preserve,en,AwgnFieldToolkit.mul_zero]
  have MR : M=Rv := normal_graph_same_tail (V (t+T)) (heads _ (by dsimp [T];omega)) M Rv MN RN (funext (fun j=>by
    have H := fit (s t) j
    rw [eq] at H
    simpa only [M,Rv,normalTail,ta,tb,te,β,ρ,coordinates] using H))
  let raw := fun l=>coordinates (A (t+T)) (β t) l+ρ t*B (t+T) l
  let ref := fun l=>η (s t)*E (t+T) l
  have Rw : Rot.run raw=Rot.run ref := by
    rw [show raw=vectorMix (coordinates (A (t+T)) (β t)) (B (t+T)) 1 (ρ t) from by
        funext l;unfold raw vectorMix;rw [Lean.Grind.Semiring.one_mul],
      Rot.mix_preserve,fixed_orthogonal_map_coordinates]
    simp only [ref,fixed_orthogonal_map_scale]
    change vectorMix (coordinates (X (t+T)) (β t)) (Y (t+T)) 1 (ρ t)=Rv
    have H : vectorMix (coordinates (X (t+T)) (β t)) (Y (t+T)) 1 (ρ t)=M := by
      funext l;unfold M vectorMix;rw [Lean.Grind.Semiring.one_mul]
    rw [H,MR]
  have F := congrFun (orthogonal_map_injective Rot raw ref Rw) j
  have D i := AwgnFieldToolkit.div_mul_cancel (a:=β t i) (show total t≠0 by have H:=(pos t).1;grind only)
  have rr := AwgnFieldToolkit.div_mul_cancel (a:=ρ t) (show total t≠0 by have H:=(pos t).1;grind only)
  have er := AwgnFieldToolkit.div_mul_cancel (a:=η (s t)) (show total t≠0 by have H:=(pos t).1;grind only)
  have ir := AwgnFieldToolkit.div_mul_cancel (a:=1) (show total t≠0 by have H:=(pos t).1;grind only)
  unfold raw ref at F
  simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at F ⊢
  dsimp [Θ,mu]
  have H0 := D 0
  have H1 := D 1
  have vv : ((β t 0/total t*A (t+T) 0 j+β t 1/total t*A (t+T) 1 j)+ρ t/total t*B (t+T) j)*total t=
      (η (s t)/total t*E (t+T) j)*total t := by grind only
  have Vv := congrArg (fun x:R=>x*(1/total t)) vv
  grind only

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
