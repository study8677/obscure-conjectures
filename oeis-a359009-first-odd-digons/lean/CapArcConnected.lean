import CapArcGraph

namespace A359009.CapArcConnected
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapIntervalConnected CapLocalContinuity CapConnected CapAlgebra CapArcGraph

theorem blend_close (z a b t : Completion) (A : Close z a) (B : Close z b) (T : CapIntervalConnected.Unit t) :
    Close z ((1-t)*a+t*b) := by
  unfold CapIntervalConnected.Unit at T
  by_cases H : t=1
  · rw [H]
    have E : (1:Completion)-1=0 := by grind
    rw [E,Semiring.zero_mul,Semiring.one_mul]
    grind
  · have s0 : 0<1-t := by grind
    unfold Close at *
    have L := mul_lt_mul_of_pos_left A.1 s0
    have U := mul_lt_mul_of_pos_left A.2 s0
    have M := mul_le_mul_of_nonneg_left (Std.le_of_lt B.1) T.1
    have V := mul_le_mul_of_nonneg_left (Std.le_of_lt B.2) T.1
    exact ⟨by grind,by grind⟩

theorem graph_connected (S W : Point) (k h d z : Completion)
    (N : 0<norm W) (H : 0<h+k) (Z : 0<z) (D : (h+k)*(h+k)+z*z=d) :
    Connected (Graph S W h k d) := by
  classical
  intro U V oU oV cover disj a b A B Ua Vb
  let lo := coordY S W a
  let hi := coordY S W b
  let v := fun t : Completion=>(1-t)*lo+t*hi
  have E (t : Completion) (T : CapIntervalConnected.Unit t) : ∃ p : Point, Graph S W h k d p∧coordY S W p=v t :=
    graph_y_exists S W k h d z N H Z D _ (blend_close z _ _ t
      (graph_y_bound S W a k h d z H Z D A) (graph_y_bound S W b k h d z H Z D B) T)
  let f := fun t : Completion=>if T : CapIntervalConnected.Unit t then Classical.choose (E t T) else a
  have Fp (t : Completion) (T : CapIntervalConnected.Unit t) : Graph S W h k d (f t) ∧ coordY S W (f t)=v t := by
    unfold f
    rw [dite_eq_left T]
    exact Classical.choose_spec (E t T)
  have F0 : f 0=a := by
    obtain ⟨G,Q⟩ := Fp 0 ⟨Std.le_refl _,by grind⟩
    apply graph_y_unique S W _ _ k h d N H G A
    unfold v lo hi at Q
    grind
  have F1 : f 1=b := by
    obtain ⟨G,Q⟩ := Fp 1 ⟨by grind,Std.le_refl _⟩
    apply graph_y_unique S W _ _ k h d N H G B
    unfold v lo hi at Q
    grind
  have local_cont (t e : Completion) (T : CapIntervalConnected.Unit t) (e0 : 0<e) :
      ∃ δ : Completion,0<δ∧∀ u : Completion,CapIntervalConnected.Unit u→Close δ (u-t)→Near e (f t) (f u) := by
    obtain ⟨b,b0,L⟩ := graph_near S W (f t) k h d z e N H Z D (Fp t T).1 e0
    let K := mag (hi-lo)+1
    have X := mag_spec (hi-lo)
    have K0 : 0<K := by unfold K; grind
    obtain ⟨δ,δ0,_,M⟩ := small_parameter b K b0 K0
    refine ⟨δ,δ0,?_⟩
    intro u U C
    apply L (f u) (Fp u U).1
    rw [(Fp u U).2,(Fp t T).2]
    have E : v u-v t=(u-t)*(hi-lo) := by unfold v; grind
    rw [E]
    exact close_mono (Std.le_of_lt M) (close_times δ0 K0 C (by unfold K; grind))
  have O (Q : Point→Prop) (o : OpenIn (Graph S W h k d) Q) :
      Open01 (fun t=>Q (f t)) := by
    intro t T Y
    obtain ⟨ε,e,L⟩ := o _ (Fp t T).1 Y
    obtain ⟨δ,D,C⟩ := local_cont t ε T e
    exact ⟨δ,D,fun u U K=>L _ (Fp u U).1 (C u U K)⟩
  exact interval01_connected (fun t=>U (f t)) (fun t=>V (f t))
    (O U oU) (O V oV) (fun t T=>cover _ (Fp t T).1)
    (fun t T=>disj _ (Fp t T).1)
    (F0.symm ▸ Ua) (F1.symm ▸ Vb)

end A359009.CapArcConnected
