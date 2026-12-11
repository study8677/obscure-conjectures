import AWGNNestedFinerGaugeRoom
import AWGNNestedPhysicalLineAntipodal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 6200000 in
theorem eighth_nested_pair_singleton_exact_balance {n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (E : Fin 4→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E)
    (cross : ∀ i j,dot (W0 i) (E j)=0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (A B : Nat→Fin 2→Fin (n+4)→R) (D : Nat→Fin (n+4)→R)
    (Θ β : Nat→Fin 2→R) (μ κ u g δA z δB : Nat→R)
    (Θp : ∀ t i,0<Θ t i) (βp : ∀ t i,0<β t i) (μp : ∀ t,0<μ t)
    (kp : ∀ t,0<κ t) (up : ∀ t,0<u t) (gp : ∀ t,0<g t)
    (aN : ∀ t i j,dot (W t i) (A t j)=0) (bN : ∀ t i j,dot (W t i) (B t j)=0)
    (dN : ∀ t i,dot (W t i) (D t)=0)
    (al : ∀ j,RealConverges (fun t=>δA t*(A t 0 j-A t 1 j)) (E 0 j))
    (dl : ∀ j,RealConverges (fun t=>z t*D t j) (E 1 j))
    (bl : ∀ j,RealConverges (fun t=>δB t*(B t 0 j-B t 1 j)) (E 2 j))
    (ql : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (E 3 j))
    (p : Fin (n+4)→R) (c : R) (cp : 0<c) (pnz : 0<dot p p)
    (ant : ∀ j,p j= -(c*E 3 j))
    (roomA : ∀ i,∃ Rb:R,0≤Rb ∧ ∃ N,∀ t,N≤t→0≤δA t/(g t*Θ t i) ∧ δA t/(g t*Θ t i)≤Rb)
    (roomD : ∃ Rb:R,0≤Rb ∧ ∃ N,∀ t,N≤t→0≤z t/(g t*μ t) ∧ z t/(g t*μ t)≤Rb)
    (roomB : ∀ i,∃ N,∀ t,N≤t→0≤δB t/(u t*β t i) ∧ δB t/(u t*β t i)≤2) :
    let M := fun t j=>coordinates (A t) (Θ t) j+μ t*D t j
    (∀ j,RealConverges (fun t=>κ t*M t j) (p j)) →
    (∀ j,RealConverges (fun t=>g t*M t j) 0) →
    ∃ J : Nat,∃ Θ' β' : Nat→Fin 2→R,∃ μ' r : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>κ (t+J)*r t/u (t+J)) c ∧
      (∀ t i,0<Θ' t i ∧ Θ (t+J) i≤2*Θ' t i ∧ Θ' t i≤2*Θ (t+J) i) ∧
      (∀ t,0<μ' t ∧ μ (t+J)≤2*μ' t ∧ μ' t≤2*μ (t+J)) ∧
      (∀ t i,0<β' t i ∧ r t*β (t+J) i≤2*β' t i ∧ β' t i≤2*(r t*β (t+J) i)) ∧
      (∀ t j,coordinates (A (t+J)) (Θ' t) j+μ' t*D (t+J) j+coordinates (B (t+J)) (β' t) j=0) := by
  intro M pm gm
  let C : Nat→Fin 4→Fin (n+4)→R := fun t=>Fin.cases (fun j=>δA t*(A t 0 j-A t 1 j))
    (Fin.cases (fun j=>z t*D t j) (Fin.cases (fun j=>δB t*(B t 0 j-B t 1 j))
      (fun _ : Fin 1=>fun j=>u t*coordinates (B t) (β t) j)))
  let P := fun t j=>κ t*M t j
  have CL i j : RealConverges (fun t=>C t i j) (E i j) := by
    refine Fin.cases (al j) (fun i=>Fin.cases (dl j) (fun j'=>Fin.cases (bl j) (fun k=>?_) j') i) i
    have H : k.succ.succ.succ=(3:Fin 4) := Fin.ext (by have h:=k.isLt;change k.val+1+1+1=3;omega)
    rw [H]
    exact ql j
  have subOrth (e x y : Fin (n+4)→R) (d : R) (a : dot e x=0) (b : dot e y=0) :
      dot e (fun j=>d*(x j-y j))=0 := by
    rw [dot_scale_right_real,AwgnFieldProjection.dot_sub,a,b]
    grind only
  have cot (Z : Fin 2→Fin (n+4)→R) (w : Fin 2→R) (u : Fin (n+4)→R)
      (h : ∀ i,dot u (Z i)=0) : dot u (coordinates Z w)=0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    have E : (fun i=>w i*dot u (Z i))=(fun _=>0) := by funext i;rw [h,AwgnFieldToolkit.mul_zero]
    rw [E,AwgnFieldProjection.finSum_zero]
  have CN t i j : dot (W t i) (C t j)=0 := by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun _=>?_) k) j) j
    · exact subOrth _ _ _ _ (aN t i 0) (aN t i 1)
    · change dot (W t i) (fun j=>z t*D t j)=0
      rw [dot_scale_right_real,dN,AwgnFieldToolkit.mul_zero]
    · exact subOrth _ _ _ _ (bN t i 0) (bN t i 1)
    · change dot (W t i) (fun j=>u t*coordinates (B t) (β t) j)=0
      rw [dot_scale_right_real,cot (B t) (β t) (W t i) (bN t i),AwgnFieldToolkit.mul_zero]
  have PN t i : dot (W t i) (P t)=0 := by
    dsimp only [P,M]
    rw [dot_scale_right_real,AwgnFieldProjection.dot_add_right,dot_scale_right_real,
      cot (A t) (Θ t) (W t i) (aN t i),dN,AwgnFieldToolkit.mul_zero,
      AwgnFieldToolkit.add_zero,AwgnFieldToolkit.mul_zero]
  obtain ⟨J,b,bL,br,small,eq⟩ := moving_nested_complement_exact_cancel W W0 E C P p 3 c WI EI cross WL CL pm CN PN cp ant
  have gL := nested_compact_gauge_gap g κ M p (fun t=>le_of_lt (gp t)) kp gm pm pnz
  have ra i := (nested_room_refine_by_finer_gauge δA g κ (fun t=>Θ t i) gp kp (fun t=>Θp t i) gL (roomA i)).2
  have rd := (nested_room_refine_by_finer_gauge z g κ μ gp kp μp gL roomD).2
  have sh {X : Nat→R} {B : R} (h : ∃ N,∀ t,N≤t→0≤X t ∧ X t≤B) :
      ∃ N,∀ t,N≤t→0≤X (t+J) ∧ X (t+J)≤B := by
    obtain ⟨N,H⟩ := h
    exact ⟨N,fun t ht=>H _ (by omega)⟩
  have eh t j : κ (t+J)*(coordinates (A (t+J)) (Θ (t+J)) j+μ (t+J)*D (t+J) j)+
      (b t 0*(δA (t+J)*(A (t+J) 0 j-A (t+J) 1 j))+
       (b t 1*(z (t+J)*D (t+J) j)+(b t 2*(δB (t+J)*(B (t+J) 0 j-B (t+J) 1 j))+
        b t 3*(u (t+J)*coordinates (B (t+J)) (β (t+J)) j))))=0 := by
    have H := eq t j
    dsimp only [P,M] at H
    have E : coordinates (C (t+J)) (b t) j=
        b t 0*(δA (t+J)*(A (t+J) 0 j-A (t+J) 1 j))+
        (b t 1*(z (t+J)*D (t+J) j)+(b t 2*(δB (t+J)*(B (t+J) 0 j-B (t+J) 1 j))+
        b t 3*(u (t+J)*coordinates (B (t+J)) (β (t+J)) j))) := by
      change finSum (fun i=>b t i*C (t+J) i j)=_
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    rwa [E] at H
  have H := nested_pair_singleton_four_columns_positive (fun t=>A (t+J)) (fun t=>B (t+J)) (fun t=>D (t+J))
    (fun t=>Θ (t+J)) (fun t=>β (t+J)) (fun t=>μ (t+J)) (fun t=>κ (t+J)) (fun t=>u (t+J))
    (fun t=>δA (t+J)) (fun t=>z (t+J)) (fun t=>δB (t+J)) (fun t=>b t 0) (fun t=>b t 1)
    (fun t=>b t 2) (fun t=>b t 3) c (fun t=>Θp _) (fun t=>βp _) (fun t=>μp _) (fun t=>kp _) (fun t=>up _)
    br cp bL (small 0 (by decide)) (small 1 (by decide)) (small 2 (by decide))
    (fun i=>sh (ra i)) (sh rd) (fun i=>sh (roomB i)) eh
  obtain ⟨rp,rl,Eq,⟨J0,h0⟩,⟨J1,h1⟩,⟨J2,h2⟩⟩ := H
  let N := J0+J1+J2
  let r := fun t=>b t 3*u (t+J)/κ (t+J)
  let a' : Nat→Fin 2→R := fun t=>Fin.cases (Θ (t+J) 0+b t 0*δA (t+J)/κ (t+J))
    (fun _=>Θ (t+J) 1-b t 0*δA (t+J)/κ (t+J))
  let m' := fun t=>μ (t+J)+b t 1*z (t+J)/κ (t+J)
  let b' : Nat→Fin 2→R := fun t=>Fin.cases (r t*β (t+J) 0+b t 2*δB (t+J)/κ (t+J))
    (fun _=>r t*β (t+J) 1-b t 2*δB (t+J)/κ (t+J))
  have assoc t : (t+N)+J=t+(N+J) := by omega
  refine ⟨N+J,fun t=>a' (t+N),fun t=>b' (t+N),fun t=>m' (t+N),fun t=>r (t+N),fun t=>rp _,?_,
    fun t i=>?_,fun t=>?_,fun t i=>?_,fun t j=>?_⟩
  · have T : RealConverges (fun t=>κ (t+J)*r t/u (t+J)) c := rl
    have H := convergence_after_common_tail _ _ T N
    simpa only [assoc] using H
  · rw [←assoc];exact h0 (t+N) i (by dsimp [N];omega)
  · rw [←assoc];exact h1 (t+N) (by dsimp [N];omega)
  · rw [←assoc];exact h2 (t+N) i (by dsimp [N];omega)
  · rw [←assoc];exact Eq (t+N) j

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
