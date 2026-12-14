import AllOrderDigonBoundaryEdges
import RootPowerIntervals

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

noncomputable def turn (u p : Point R) : Point R := u.cmul p
noncomputable def conj (u : Point R) : Point R := ⟨u.x,-u.y⟩
noncomputable def Carrier.turn (u : Point R) (a : Carrier) : Carrier :=
  ⟨A359AllOrder.turn u a.center,a.rsq,a.positive⟩

theorem turn_assoc (w u p : Point R) : turn w (turn u p)=turn (turn w u) p := by
  apply point_ext_rc <;> grind [turn,Point.cmul]

theorem turn_identity (p : Point R) : turn Point.one p=p := by
  apply point_ext_rc <;> grind [turn,Point.cmul,Point.one]

theorem turn_conj_unit (u : Point R) (hu : u.normSq=1) : turn (conj u) u=Point.one := by
  apply point_ext_rc <;> grind [turn,conj,Point.cmul,Point.normSq,Point.one]

theorem turn_undo (u p : Point R) (hu : u.normSq=1) : turn (conj u) (turn u p)=p := by
  rw [turn_assoc,turn_conj_unit u hu,turn_identity]

theorem conj_norm (u : Point R) : (conj u).normSq=u.normSq := by
  grind [conj,Point.normSq]

theorem conj_twice (u : Point R) : conj (conj u)=u := by
  apply point_ext_rc <;> grind [conj]

theorem turn_surj (u p : Point R) (hu : u.normSq=1) : turn u (turn (conj u) p)=p := by
  have h := turn_undo (conj u) p (by rw [conj_norm,hu])
  rwa [conj_twice] at h

theorem turn_injective (u : Point R) (hu : u.normSq=1) : Function.Injective (turn u) := by
  intro p q e
  have h := congrArg (turn (conj u)) e
  rwa [turn_undo u p hu,turn_undo u q hu] at h

theorem turn_comp_power (u : Point R) (hu : u.normSq=1) (a : Carrier) (p : Point R) :
    (a.turn u).power (turn u p)=a.power p := by
  have H : ((turn u p).sub (turn u a.center)).normSq =
      u.normSq*(p.sub a.center).normSq := by
    grind [turn,Point.cmul,Point.sub,Point.normSq]
  unfold Carrier.power Carrier.turn circlePower
  rw [H,hu]
  grind

theorem carrier_turn_injective (u : Point R) (hu : u.normSq=1) : Function.Injective (Carrier.turn u) := by
  intro a b E
  have A := congrArg Carrier.center E
  have B := congrArg Carrier.rsq E
  change turn u a.center=turn u b.center at A
  change a.rsq=b.rsq at B
  exact Carrier.ext_fields (turn_injective u hu A) B

theorem turn_keeps_origin (u : Point R) : turn u ⟨0,0⟩=⟨0,0⟩ := by
  apply point_ext_rc <;> grind [turn,Point.cmul]

theorem turn_fix_nonzero (u p : Point R) (nz : p.x≠0∨p.y≠0) (hp : turn u p=p) :
    u=Point.one := by
  have eq : (u.sub Point.one).cmul p=⟨0,0⟩ := by
    have hx := congrArg Point.x hp
    have hy := congrArg Point.y hp
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.sub,Point.one]
  have q := norm_positive_of_nonzero_coord p nz
  have prod : (u.sub Point.one).normSq * p.normSq = 0 := by
    have fact : ((u.sub Point.one).cmul p).normSq=(u.sub Point.one).normSq*p.normSq := by
      grind [Point.cmul,Point.normSq]
    rw [eq] at fact
    grind [Point.normSq]
  have z := zero_factor_right p.normSq (u.sub Point.one).normSq (by grind) (by grind)
  by_cases h : u=Point.one
  · exact h
  · have ne : (u.sub Point.one).x≠0∨(u.sub Point.one).y≠0 := by
      by_cases hx : (u.sub Point.one).x≠0
      · exact Or.inl hx
      · by_cases hy : (u.sub Point.one).y≠0
        · exact Or.inr hy
        · exfalso
          apply h
          apply point_ext_rc <;> grind [Point.sub]
    have pos := norm_positive_of_nonzero_coord (u.sub Point.one) ne
    grind

theorem turn_order_two (u : Point R) (e : turn u u=Point.one) (ne : u≠Point.one) :
    u=⟨-1,0⟩ := by
  have hx := congrArg Point.x e
  have hy := congrArg Point.y e
  change u.x*u.x-u.y*u.y=1 at hx
  change u.x*u.y+u.y*u.x=0 at hy
  have ux : u.x≠0 := by
    intro h
    rw [h] at hx
    have yy := zsq_nonneg u.y
    simp only [Semiring.zero_mul] at hx
    grind
  have yy := zero_factor_right u.x u.y ux (by grind)
  have sq : u.x*u.x=1 := by grind
  have nm : u.x≠1 := fun h=>ne (point_ext_rc _ _ h yy)
  have xminus : u.x-1≠0 := by grind
  have x := zero_factor_right (u.x-1) (u.x+1) xminus (by grind)
  exact point_ext_rc _ _ (by grind) yy

theorem turn_half (p : Point R) : turn ⟨-1,0⟩ p=opposite p := by
  apply point_ext_rc <;> grind [turn,Point.cmul,opposite]

theorem turn_cont (u : Point R) (x : Nat→Point R) (p : Point R) (h : SeqConvergesPoint x p) :
    SeqConvergesPoint (fun n=>turn u (x n)) (turn u p) := by
  exact ⟨limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const u.x) h.1)
    (limit_mul _ _ _ _ (limit_const u.y) h.2),
    limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const u.x) h.2)
    (limit_mul _ _ _ _ (limit_const u.y) h.1)⟩

theorem turn_closure (A : PlaneSet) (u p : Point R) (hu : u.normSq=1)
    (h : BoxClosure A p) : BoxClosure (fun q=>A (turn (conj u) q)) (turn u p) := by
  obtain ⟨x,hx,a,b⟩ := (seqClosure_iff_boxClosure A p).mpr h
  apply (seqClosure_iff_boxClosure _ _).mp
  refine ⟨fun n=>turn u (x n),fun n=>?_,turn_cont u x p ⟨a,b⟩⟩
  change A (turn (conj u) (turn u (x n)))
  rw [turn_undo u _ hu]
  exact hx n

#print axioms turn_fix_nonzero
#print axioms turn_order_two
#print axioms turn_closure
end A359AllOrder
