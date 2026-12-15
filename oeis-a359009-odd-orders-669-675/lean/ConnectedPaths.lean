import CrescentFrontier
import LiteralPathDigon

namespace A359IVT
open AwgnCompletion
local notation "R" => RatCompletion
theorem ivtOn (f : R → R) (a b : R)
    (cont : ∀ (x : Nat→R) (q : R), (∀ n,a≤x n ∧ x n≤b) →
      a≤q → q≤b → RealConverges x q → RealConverges (fun n => f (x n)) (f q))
    (ho : a≤b) (ha : f a≤0) (hb : 0≤f b) :
    ∃ c, a≤c ∧ c≤b ∧ f c=0 := by
  let lo := fun n=>(chain f a b n).1
  let hi := fun n=>(chain f a b n).2
  have J n := invariant f a b ho ha hb n
  have steps n :
      lo n≤lo (n+1) ∧ hi (n+1)≤hi n ∧ hi (n+1)-lo (n+1)=(hi n-lo n)/2 :=
    (step_spec f (chain f a b n) (J n).2.1 (J n).2.2.2.1 (J n).2.2.2.2).2
  have lm i j (h : i≤j) : lo i≤lo j := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step q _ ih => exact AwgnFieldToolkit.le_trans ih (steps q).1
  have hm i j (h : i≤j) : hi j≤hi i := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step q _ ih => exact AwgnFieldToolkit.le_trans (steps q).2.1 ih
  have hlo n : lo n≤b := AwgnFieldToolkit.le_trans (J n).2.1 (J n).2.2.1
  have hhi n : -hi n≤-a := by
    have t := AwgnFieldToolkit.le_trans (J n).1 (J n).2.1
    change a≤hi n at t
    grind
  obtain ⟨c,hc⟩ := monotone_bounded_real_converges lo b lm hlo
  obtain ⟨d0,hd0⟩ := monotone_bounded_real_converges (fun n => -hi n) (-a)
    (fun i j h=>by have G:=hm i j h;grind) hhi
  let d := -d0
  have hd : RealConverges hi d := by
    have G := limit_neg _ _ hd0
    have E : (fun n=> - -hi n)=hi := by funext n;grind
    rwa [E] at G
  have D := limit_sub _ _ _ _ hd hc
  have D' := limit_sub _ _ _ _
    (fun ε he=>by obtain ⟨N,H⟩ := hd ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>hi (n+1)) d)
    (fun ε he=>by obtain ⟨N,H⟩ := hc ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>lo (n+1)) c)
  have Dhalf := limit_mul _ _ _ _ D (limit_const ((1:R)/2))
  have E : (fun n=>hi (n+1)-lo (n+1))=(fun n=>(hi n-lo n)*((1:R)/2)) := by
    funext n
    rw [(steps n).2.2]
    grind
  rw [E] at D'
  have W := limit_unique _ _ _ D' Dhalf
  have eq : c=d := by grind
  have A := limit_preserves_le _ _ _ _ (limit_const a) hc ⟨0,fun n _ => (J n).1⟩
  have B := limit_preserves_le _ _ _ _ hc (limit_const b) ⟨0,fun n _ => hlo n⟩
  have loI n : a≤lo n ∧ lo n≤b := ⟨(J n).1,hlo n⟩
  have hiI n : a≤hi n ∧ hi n≤b :=
    ⟨AwgnFieldToolkit.le_trans (J n).1 (J n).2.1,(J n).2.2.1⟩
  have F1 := limit_preserves_le _ _ _ _ (cont lo c loI A B hc) (limit_const (0:R))
    ⟨0,fun n _ => (J n).2.2.2.1⟩
  have F2 := limit_preserves_le _ _ _ _ (limit_const (0:R)) (cont hi d hiI (eq ▸ A) (eq ▸ B) hd)
    ⟨0,fun n _ => (J n).2.2.2.2⟩
  exact ⟨c,A,B,by rw [← eq] at F2;grind⟩

end A359IVT

namespace A359Topology
open IntCap AwgnCompletion A359IVT Lean.Grind
local notation "R" => RatCompletion
abbrev PlaneSet := Point R → Prop
def SeqConvergesPoint (x : Nat→Point R) (a : Point R) : Prop :=
  RealConverges (fun n => (x n).x) a.x ∧ RealConverges (fun n => (x n).y) a.y

def RelOpen (S U : PlaneSet) : Prop :=
  ∀ p, S p → U p → ∀ x, (∀ n,S (x n)) → SeqConvergesPoint x p →
    ∃ N : Nat, ∀ n, N≤n→U (x n)

def Connected (S : PlaneSet) : Prop :=
  ∀ U V : PlaneSet, RelOpen S U → RelOpen S V →
    (∀ p,S p→U p∨V p) → (∀ p,S p→U p→V p→False) →
    ∀ a b, S a → S b → U a → V b → False

def ConnectedComponent (S : PlaneSet) (a b : Point R) : Prop :=
  ∃ C : PlaneSet, Connected C ∧ (∀ p,C p→S p) ∧ C a ∧ C b

theorem eventual_const (f : Nat→R) (a : R)
    (h : ∃ N, ∀ n,N≤n→f n=a) : RealConverges f a := by
  obtain ⟨N,h⟩ := h
  intro ε hε
  exact ⟨N,fun n hn=>by rw [h n hn];grind⟩

noncomputable def tag (U : PlaneSet) (a : Point R) : R := by
  classical
  exact if U a then -1 else 1

theorem connected_of_paths (S : PlaneSet) (H : ∀ a b,S a→S b→PathIn S a b) :
    Connected S := by
  intro U V hU hV cover disj a b ha hb ua vb
  obtain ⟨P,pc,p0,p1,path⟩ := H a b ha hb
  let f := fun t=>tag U (P t)
  have cont : ∀ (x : Nat→R) (q : R), (∀ n,0≤x n ∧ x n≤1) →
      0≤q → q≤1 → RealConverges x q → RealConverges (fun n=>f (x n)) (f q) := by
    intro x q hx l u conv
    have ps := path q l u
    have xs : ∀ n,S (P (x n)) := fun n=>path (x n) (hx n).1 (hx n).2
    have qconv : SeqConvergesPoint (fun n=>P (x n)) (P q) :=
      ⟨pc.1 x q conv,pc.2 x q conv⟩
    rcases cover (P q) ps with uq|vq
    · obtain ⟨N,M⟩ := hU (P q) ps uq _ xs qconv
      apply eventual_const
      refine ⟨N,fun n hn=>?_⟩
      have un := M n hn
      classical
      dsimp [f,tag]
      rw [ite_eq_left uq,ite_eq_left un]
    · obtain ⟨N,M⟩ := hV (P q) ps vq _ xs qconv
      apply eventual_const
      refine ⟨N,fun n hn=>?_⟩
      have an : ¬U (P (x n)) := fun g=>disj _ (xs n) g (M n hn)
      have aq : ¬U (P q) := fun g=>disj _ ps g vq
      classical
      dsimp [f,tag]
      rw [ite_eq_right aq,ite_eq_right an]
  have h0 : f 0≤0 := by
    classical
    dsimp [f,tag];rw [p0,ite_eq_left ua];grind
  have h1 : 0≤f 1 := by
    classical
    have h : ¬U b := fun t=>disj _ hb t vb
    dsimp [f,tag];rw [p1,ite_eq_right h];grind
  obtain ⟨z,zl,zh,ze⟩ := ivtOn f 0 1 cont (by grind) h0 h1
  classical
  dsimp [f,tag] at ze
  split at ze <;> grind

def ScalarContinuous (f : Point R → R) : Prop :=
  ∀ (x : Nat→Point R) (a : Point R), SeqConvergesPoint x a →
    RealConverges (fun n=>f (x n)) (f a)

theorem positive_open (S : PlaneSet) (f : Point R → R) (hf : ScalarContinuous f) :
    RelOpen S (fun p=>0<f p) := by
  intro p ps hp x hx hconv
  obtain ⟨N,H⟩ := hf x p hconv (f p) hp
  exact ⟨N,fun n hn=>by have := (H n hn).2;grind⟩

theorem negative_open (S : PlaneSet) (f : Point R → R) (hf : ScalarContinuous f) :
    RelOpen S (fun p=>f p<0) := by
  intro p ps hp x hx hconv
  obtain ⟨N,H⟩ := hf x p hconv (-f p) (by grind)
  exact ⟨N,fun n hn=>by have := (H n hn).1;grind⟩

theorem connected_neg_rigid (S : PlaneSet) (f : Point R→R)
    (hs : Connected S) (hf : ScalarContinuous f)
    (nz : ∀ p,S p→f p≠0) (a b : Point R) (ha : S a) (hb : S b) (h : f a<0) : f b<0 := by
  by_cases e : f b<0
  · exact e
  · exact False.elim (hs (fun p=>f p<0) (fun p=>0<f p)
      (negative_open S f hf) (positive_open S f hf)
      (fun p hp=>by have := nz p hp;grind)
      (fun p _ h1 h2=>by grind) a b ha hb h (by have := nz b hb;grind))

theorem connected_pos_rigid (S : PlaneSet) (f : Point R→R)
    (hs : Connected S) (hf : ScalarContinuous f)
    (nz : ∀ p,S p→f p≠0) (a b : Point R) (ha : S a) (hb : S b) (h : 0<f a) : 0<f b := by
  by_cases e : 0<f b
  · exact e
  · exact False.elim (hs (fun p=>0<f p) (fun p=>f p<0)
      (positive_open S f hf) (negative_open S f hf)
      (fun p hp=>by have := nz p hp;grind)
      (fun p _ h1 h2=>by grind) a b ha hb h (by have := nz b hb;grind))

theorem sc_add {f g : Point R → R} (hf : ScalarContinuous f) (hg : ScalarContinuous g) :
    ScalarContinuous (fun u=>f u+g u) :=
  fun _ _ h => limit_add _ _ _ _ (hf _ _ h) (hg _ _ h)

theorem sc_sub {f g : Point R → R} (hf : ScalarContinuous f) (hg : ScalarContinuous g) :
    ScalarContinuous (fun u=>f u-g u) :=
  fun _ _ h => limit_sub _ _ _ _ (hf _ _ h) (hg _ _ h)

theorem sc_mul {f g : Point R → R} (hf : ScalarContinuous f) (hg : ScalarContinuous g) :
    ScalarContinuous (fun u=>f u*g u) :=
  fun _ _ h => limit_mul _ _ _ _ (hf _ _ h) (hg _ _ h)

theorem sc_powerSmall (c : CapData) : ScalarContinuous c.powerSmall :=
  sc_sub (sc_add (sc_mul (fun _ _ h=>h.1) (fun _ _ h=>h.1))
    (sc_mul (fun _ _ h=>h.2) (fun _ _ h=>h.2))) (fun _ _ _ => limit_const c.small)

theorem sc_powerLarge (c : CapData) : ScalarContinuous c.powerLarge :=
  let dx := sc_sub (fun _ _ h=>h.1) (fun _ _ _=>limit_const c.d)
  sc_sub (sc_add (sc_mul dx dx) (sc_mul (fun _ _ h=>h.2) (fun _ _ h=>h.2)))
    (fun _ _ _=>limit_const c.big)

end A359Topology
