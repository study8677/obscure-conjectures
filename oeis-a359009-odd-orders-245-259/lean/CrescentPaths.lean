import CrescentSlices
import CompletionIVT

namespace A359Topology
open AwgnCompletion A359IVT Lean.Grind
open IntCap (Point)
local notation "R" => RatCompletion

theorem root_nonneg_total (a : R) : 0≤root a := by
  by_cases h : 0≤a
  · exact root_nonneg h
  · unfold root
    rw [dite_eq_right h]
    exact AwgnFieldToolkit.le_refl

theorem root_eq_zero_of_neg {a : R} (h : a<0) : root a=0 := by
  unfold root
  rw [dite_eq_right (by grind : ¬0≤a)]

theorem root_sub_lt_of_close (a b e : R) (he : 0<e) (h : a-b<e*e) :
    root a-root b<e := by
  by_cases ha : 0≤a
  · by_cases hb : 0≤b
    · by_cases hc : root a-root b<e
      · exact hc
      · have A := root_spec ha
        have B := root_spec hb
        have h1 : e≤root a-root b := by grind
        have h2 : e≤root a+root b := by grind
        have h3 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right h1 (show 0≤e by grind)
        have h4 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left h2
          (show 0≤root a-root b by grind)
        grind
    · have bz : root b=0 := root_eq_zero_of_neg (by grind)
      rw [bz]
      by_cases hc : root a<e
      · grind
      · have A := root_spec ha
        have h1 := IntCap.square_mono_nonneg e (root a) (by grind) (by grind)
        grind
  · have az : root a=0 := root_eq_zero_of_neg (by grind)
    rw [az]
    have B := root_nonneg_total b
    grind

theorem limit_root (x : Nat→R) (a : R) (h : RealConverges x a) :
    RealConverges (fun n=>root (x n)) (root a) := by
  intro e he
  obtain ⟨N,H⟩ := h (e*e) (AwgnFieldToolkit.mul_pos he he)
  exact ⟨N,fun n hn => ⟨root_sub_lt_of_close _ _ _ he (H n hn).1,
                        root_sub_lt_of_close _ _ _ he (H n hn).2⟩⟩

theorem cont_id : SeqContinuous (fun x : R => x) := fun _ _ h => h
theorem cont_const (a : R) : SeqContinuous (fun _ => a) := fun _ _ _ => limit_const _
theorem cont_add {f g : R→R} (h : SeqContinuous f) (k : SeqContinuous g) :
    SeqContinuous (fun t => f t+g t) := fun _ _ l => limit_add _ _ _ _ (h _ _ l) (k _ _ l)
theorem cont_sub {f g : R→R} (h : SeqContinuous f) (k : SeqContinuous g) :
    SeqContinuous (fun t => f t-g t) := fun _ _ l => limit_sub _ _ _ _ (h _ _ l) (k _ _ l)
theorem cont_mul {f g : R→R} (h : SeqContinuous f) (k : SeqContinuous g) :
    SeqContinuous (fun t => f t*g t) := fun _ _ l => limit_mul _ _ _ _ (h _ _ l) (k _ _ l)
theorem cont_root {f : R→R} (h : SeqContinuous f) :
    SeqContinuous (fun t => root (f t)) := fun _ _ l => limit_root _ _ (h _ _ l)
theorem cont_neg {f : R→R} (h : SeqContinuous f) :
    SeqContinuous (fun t => -f t) := fun _ _ l => limit_neg _ _ (h _ _ l)
theorem cont_comp {f g : R→R} (h : SeqContinuous f) (k : SeqContinuous g) :
    SeqContinuous (fun t => f (g t)) := fun _ _ l => h _ _ (k _ _ l)

theorem CapData.left_cont (c : CapData) : SeqContinuous c.left :=
  cont_neg (cont_root (cont_sub (cont_const _) (cont_mul cont_id cont_id)))

theorem CapData.right_cont (c : CapData) : SeqContinuous c.right :=
  cont_sub (cont_const _) (cont_root (cont_sub (cont_const _) (cont_mul cont_id cont_id)))

def SegmentContinuous (P : R → Point R) : Prop :=
  SeqContinuous (fun t => (P t).x) ∧ SeqContinuous (fun t => (P t).y)

def PathIn (S : Point R → Prop) (a b : Point R) : Prop :=
  ∃ P : R → Point R, SegmentContinuous P ∧ P 0=a ∧ P 1=b ∧
    ∀ t, 0≤t → t≤1 → S (P t)

def CapData.inside (c : CapData) (p : Point R) : Prop :=
  p.x*p.x+p.y*p.y<c.small ∧ c.big<(p.x-c.d)*(p.x-c.d)+p.y*p.y

def lerp (a b t : R) : R := a+t*(b-a)

theorem lerp_cont (a b : R) : SeqContinuous (lerp a b) :=
  cont_add (cont_const a) (cont_mul cont_id (cont_const (b-a)))

theorem lerp_bounds (a b t lo hi : R) (ht : 0≤t) (hu : t≤1)
    (ha : lo<a) (hb : lo<b) (ha' : a<hi) (hb' : b<hi) :
    lo<lerp a b t ∧ lerp a b t<hi := by
  have hp : 0≤1-t := by grind
  by_cases h : 0<t
  · have G := AwgnFieldToolkit.mul_pos h (show 0<b-lo by grind)
    have H := AwgnFieldToolkit.mul_pos h (show 0<hi-b by grind)
    have G' := AwgnFieldToolkit.mul_nonneg hp (show 0≤a-lo by grind)
    have H' := AwgnFieldToolkit.mul_nonneg hp (show 0≤hi-a by grind)
    unfold lerp
    grind
  · unfold lerp
    grind

theorem cap_inside_path (c : CapData) (hc : Admissible c) (p q : Point R)
    (hp : c.inside p) (hq : c.inside q) :
    PathIn c.inside p q := by
  obtain ⟨hpY,hpL,hpR⟩ := (strict_slice c hc p.x p.y).mp hp
  obtain ⟨hqY,hqL,hqR⟩ := (strict_slice c hc q.x q.y).mp hq
  let y := lerp p.y q.y
  let s₁ := (p.x-c.left p.y)/(c.right p.y-c.left p.y)
  let s₂ := (q.x-c.left q.y)/(c.right q.y-c.left q.y)
  let s := lerp s₁ s₂
  let f := fun u=>lerp (c.left (y u)) (c.right (y u)) (s u)
  let Y := root c.h2
  have hy0 := root_pos hc.hpos
  have hYsq := root_sq (show 0≤c.h2 by have := hc.hpos; grind)
  have range {u : R} (h : u*u<c.h2) : -Y<u ∧ u<Y := by
    have ht : u*u<Y*Y := by rw [hYsq]; exact h
    have H : 0≤Y := by grind
    by_cases hu : 0≤u
    · have u1 := (nonneg_square_lt_iff hu H).mp ht
      grind
    · have u2 := (nonneg_square_lt_iff (show 0≤-u by grind) H).mp
        (show (-u)*(-u)<Y*Y by grind)
      grind
  have pos₁ : 0<c.right p.y-c.left p.y := by grind
  have pos₂ : 0<c.right q.y-c.left q.y := by grind
  have sf₁ : s₁*(c.right p.y-c.left p.y)=p.x-c.left p.y :=
    Field.div_mul_cancel (by grind)
  have sf₂ : s₂*(c.right q.y-c.left q.y)=q.x-c.left q.y :=
    Field.div_mul_cancel (by grind)
  have hS₁ : 0<s₁ ∧ s₁<1 := by
    constructor
    · by_cases h : 0<s₁
      · exact h
      · have q := AwgnFieldToolkit.mul_nonneg (show 0≤-s₁ by grind)
          (show 0≤c.right p.y-c.left p.y by grind)
        grind
    · by_cases h : s₁<1
      · exact h
      · have q := AwgnFieldToolkit.mul_nonneg (show 0≤s₁-1 by grind)
          (show 0≤c.right p.y-c.left p.y by grind)
        grind
  have hS₂ : 0<s₂ ∧ s₂<1 := by
    constructor
    · by_cases h : 0<s₂
      · exact h
      · have q := AwgnFieldToolkit.mul_nonneg (show 0≤-s₂ by grind)
          (show 0≤c.right q.y-c.left q.y by grind)
        grind
    · by_cases h : s₂<1
      · exact h
      · have q := AwgnFieldToolkit.mul_nonneg (show 0≤s₂-1 by grind)
          (show 0≤c.right q.y-c.left q.y by grind)
        grind
  have hyc : SeqContinuous y := lerp_cont _ _
  have hsc : SeqContinuous s := lerp_cont _ _
  have LC := cont_comp c.left_cont hyc
  have RC := cont_comp c.right_cont hyc
  have fc : SeqContinuous f := cont_add LC (cont_mul hsc (cont_sub RC LC))
  refine ⟨fun t=>⟨f t,y t⟩,⟨fc,hyc⟩,?_,?_,?_⟩
  · have e1 : y 0=p.y := by dsimp [y,lerp];grind
    have e2 : s 0=s₁ := by dsimp [s,lerp];grind
    have e3 : f 0=p.x := by dsimp [f];rw [e1,e2];unfold lerp;grind
    cases p
    simp_all
  · have e1 : y 1=q.y := by dsimp [y,lerp];grind
    have e2 : s 1=s₂ := by dsimp [s,lerp];grind
    have e3 : f 1=q.x := by dsimp [f];rw [e1,e2];unfold lerp;grind
    cases q
    simp_all
  · intro t ht hu
    have py := range hpY
    have qy := range hqY
    have ty := lerp_bounds p.y q.y t (-Y) Y ht hu py.1 qy.1 py.2 qy.2
    have yy : y t*y t<c.h2 := by
      rw [← hYsq]
      by_cases h : 0≤y t
      · exact square_lt_nonneg h ty.2
      · have g := square_lt_nonneg (show 0≤-y t by grind) (show -y t<Y by have := ty.1;grind)
        grind
    have q := slice_strict_nonempty c hc (y t) yy
    have st := lerp_bounds s₁ s₂ t 0 1 ht hu hS₁.1 hS₂.1 hS₁.2 hS₂.2
    have L := AwgnFieldToolkit.mul_pos st.1
      (show 0<c.right (y t)-c.left (y t) by grind)
    have U := AwgnFieldToolkit.mul_pos (show 0<1-s t by have := st.2;grind)
      (show 0<c.right (y t)-c.left (y t) by grind)
    apply (strict_slice c hc (f t) (y t)).mpr
    unfold f lerp
    exact ⟨yy,by grind,by grind⟩

#print axioms limit_root
#print axioms cap_inside_path
end A359Topology
