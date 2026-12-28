/-
Copyright (c) 2026 Guillaume Baud and the Left to Solve contributors, Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from the proof of `11/2 ≤ R` by @thatoneguy006 (Codex, model gpt-6), Left to Solve,
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/e-byz-line-search.lean (December 2026).
Changes by Valentin Strach, with Claude Opus 5.6 (28 December 2026): constant 6 instead of 11/2, analysis of the two
late robots at the time the first one reaches the target, weaker hypothesis `Calm`, evacuation. The structure and
several lemmas are kept.
-/
module

public import ThreeRobots.Statement

/-!
# Three robots, one liar: no strategy beats ratio 6

The proof is explained in `note/note.md`. The method, multiplying search budgets, goes back to Kupavskii and Welzl
(arXiv:1707.05077).

We follow the two late robots up to the time `u` when the first of them reaches the target. The first one has then
spent at most `(u - x)/2`, the second one at most `(6x - x)/2 = 5x/2`, and both keep a delay of at least `(u - x)/2`.
-/

@[expose] public section

namespace ThreeRobots

open Set

def PathOK (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ t-s

theorem PathOK.cont {f : ℝ → ℝ} (hf : PathOK f) (T : ℝ) :
    ContinuousOn f (Icc 0 T) := by
  suffices LipschitzOnWith 1 f (Icc 0 T) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.2 x y hx.1 h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.2 y x hy.1 h

def Hit (f : ℝ → ℝ) (x T : ℝ) : Prop := ∃ t ∈ Icc 0 T, f t = x

theorem first {f : ℝ → ℝ} {x T : ℝ} (hf : PathOK f) (h : Hit f x T) :
    ∃ t ∈ Icc 0 T, f t = x ∧ ∀ s, 0 ≤ s → s < t → f s ≠ x := by
  have hc : IsCompact (Icc 0 T ∩ f ⁻¹' {x}) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.cont T).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨t,⟨ht,eq⟩,hm⟩ := hc.exists_isMinOn (by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,he⟩) continuousOn_id
  refine ⟨t,ht,eq,fun s hs st he => ?_⟩
  exact (not_le.mpr st) (hm (a := s) ⟨⟨hs,st.le.trans ht.2⟩, he⟩)

def quiet : History := fun _ _ => False

theorem Protocol.calm {p : Plan} (hp : Protocol p) : Calm p := by
  refine ⟨hp.1,hp.2.1,hp.2.2.1,fun x hx b T hT => ?_⟩
  obtain ⟨h,a,c⟩ := hp.2.2.2 x hx b (fun _ => False) T hT
  exact ⟨h,a,fun s h0 h1 => (c s h0 h1).mp⟩

/-- When the faulty robot stays silent, both other robots report the target in time. -/
def Reached (p : Plan) (R : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ |x| → ∀ b h, Possible p x b h (R*|x|) →
    (∀ s, 0 ≤ s → s ≤ R*|x| → ¬ h b s) → ∀ j, j ≠ b → ∃ t, 0 ≤ t ∧ t ≤ R*|x| ∧ h j t

theorem Evacuates.reached {p : Plan} {R : ℝ} (he : Evacuates p R) : Reached p R := by
  intro x hx b h real quiet' j jb
  obtain ⟨t,t0,tR,e⟩ := he x hx b h real quiet' j jb
  exact ⟨t,t0,tR,(real j jb t t0 tR).mpr e⟩

/-- If `b` is silent and `j` reports nothing, the third robot may be the liar. -/
theorem reached_of_guarantees {p : Plan} {R : ℝ} (hp : Calm p) (hR : 0 ≤ R)
    (hg : Guarantees p R) : Reached p R := by
  intro x hx b h real sil j jb
  by_contra! no
  obtain ⟨i,all⟩ : ∃ i, ∀ a : Robot, a = i ∨ a = j ∨ a = b := by
    clear no sil real
    revert jb
    revert j b
    decide
  have D0 : 0 ≤ R*|x| := by positivity
  have other : Possible p (R*|x|+|x|+1) i h (R*|x|) := by
    intro a ai t t0 tR
    have none : ¬ h a t := by
      rcases all a with rfl|rfl|rfl
      · exact (ai rfl).elim
      · exact no t t0 tR
      · exact sil t t0 tR
    have pos := hp.2.1 h a 0 t le_rfl t0
    rw [hp.1,sub_zero,sub_zero] at pos
    exact iff_of_false none (by linarith [le_abs_self (p h a t)])
  have := hg x (R*|x|+|x|+1) hx (by linarith [le_abs_self (R*|x|+|x|+1)]) b i h real other
  linarith [le_abs_self x]


/-- `x` is visited strictly before time `T`. -/
def HitB (f : ℝ → ℝ) (x T : ℝ) : Prop := ∃ t, 0 ≤ t ∧ t < T ∧ f t = x

theorem silent {p : Plan} (hp : Calm p) {x T : ℝ} {i j b : Robot}
    (all : ∀ a : Robot, a = i ∨ a = j ∨ a = b)
    (hi : ¬HitB (p quiet i) x T) (hj : ¬HitB (p quiet j) x T)
    {h : History} (reports : ∀ a t, 0 ≤ t → t < T → h a t → a ≠ b ∧ p h a t = x) :
    SameBefore h quiet T := by
  have path : ∀ a, PathOK (p h a) := fun a => ⟨hp.1 h a,hp.2.1 h a⟩
  have stop : ∀ a, a = i ∨ a = j → ∀ t, 0 ≤ t → t < T → p h a t = x →
      SameBefore h quiet t → False := by
    intro a ha t h0 ht eq sh
    rw [hp.2.2.1 h quiet t h0 sh] at eq
    rcases ha with rfl | rfl
    · exact hi ⟨t,h0,ht,eq⟩
    · exact hj ⟨t,h0,ht,eq⟩
  have no : ∀ a, a = i ∨ a = j → ¬HitB (p h a) x T := by
    rintro a ha ⟨w,w0,wT,ew⟩
    obtain ⟨t,ht,et,mt⟩ := first (path a) (show Hit (p h a) x w from ⟨w,⟨w0,le_rfl⟩,ew⟩)
    have tT : t < T := lt_of_le_of_lt ht.2 wT
    by_cases early : ∃ c, (c = i ∨ c = j) ∧ ∃ s, 0 ≤ s ∧ s < t ∧ p h c s = x
    · obtain ⟨c,hc,s,hs,st,es⟩ := early
      obtain ⟨u,hu,eu,mu⟩ := first (path c) (show Hit (p h c) x s from ⟨s,⟨hs,le_rfl⟩,es⟩)
      have ac : a ≠ c := by rintro rfl; exact mt s hs st es
      apply stop c hc u hu.1 (by linarith [hu.2]) eu
      intro d v hv vu
      refine iff_false_intro fun hd => ?_
      obtain ⟨db,ed⟩ := reports d v hv (by linarith [hu.2]) hd
      have hd' : d = a ∨ d = c := by
        rcases all d with rfl | rfl | rfl <;> grind
      rcases hd' with rfl | rfl
      · exact mt v hv (by linarith [hu.2]) ed
      · exact mu v hv vu ed
    · apply stop a ha t ht.1 tT et
      intro c v hv vt
      refine iff_false_intro fun hcv => ?_
      obtain ⟨cb,ec⟩ := reports c v hv (vt.trans tT) hcv
      exact early ⟨c,by have := all c; grind,v,hv,vt,ec⟩
  intro a t ht lt
  refine iff_false_intro fun hat => ?_
  obtain ⟨ab,ea⟩ := reports a t ht lt hat
  exact no a (by have := all a; grind) ⟨t,ht,lt,ea⟩

/-- Neither `i` nor `j` has met `x` before time `u`. Then `j` can still join `x` by time `6|x|`. -/
theorem chase {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ |x|) {i j : Robot} (ij : i ≠ j)
    {u : ℝ} (u0 : 0 ≤ u) (uD : u ≤ 6*|x|)
    (hi : ¬HitB (p quiet i) x u) (hj : ¬HitB (p quiet j) x u) :
    |p quiet j u - x| ≤ 6*|x| - u := by
  obtain ⟨b,all⟩ : ∃ b, ∀ a : Robot, a = i ∨ a = j ∨ a = b := by
    clear hi hj
    revert ij
    revert i j
    decide
  have dd : R*|x| ≤ 6*|x| := mul_le_mul_of_nonneg_right hr (abs_nonneg x)
  have jb : j ≠ b := by
    rintro rfl
    have h0 := all 0
    have h1 := all 1
    have h2 := all 2
    grind
  obtain ⟨h,real,fault⟩ := hp.2.2.2 x hx b (6*|x|) (by linarith)
  have reports : ∀ a t, 0 ≤ t → t < u → h a t → a ≠ b ∧ p h a t = x := by
    intro a t ht le hat
    have ab : a ≠ b := by
      rintro rfl
      exact fault t ht (le.le.trans uD) hat
    exact ⟨ab,(real a ab t ht (le.le.trans uD)).mp hat⟩
  have sh := silent hp all hi hj reports
  have eq := hp.2.2.1 h quiet _ u0 sh j
  obtain ⟨t,t0,tR,hit⟩ := hg x hx b h (fun a ab t ht le => real a ab t ht (le.trans dd))
    (fun t ht le => fault t ht (le.trans dd)) j jb
  rcases lt_or_ge t u with st | st
  · exact ((sh j t t0 st).mp hit).elim
  · have atx := (real j jb t t0 (tR.trans dd)).mp hit
    have v := hp.2.1 h j _ t u0 st
    rw [atx,eq,abs_sub_comm] at v
    linarith

/-- The first meeting of `i` or `j` with `x` happens by time `6|x|`. -/
theorem meet {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ |x|) {i j : Robot} (ij : i ≠ j) :
    ∃ u, 0 ≤ u ∧ u ≤ 6*|x| ∧ (p quiet i u = x ∨ p quiet j u = x) ∧
      ¬HitB (p quiet i) x u ∧ ¬HitB (p quiet j) x u := by
  have D0 : 0 ≤ 6*|x| := by positivity
  have path : ∀ m, PathOK (p quiet m) := fun m => ⟨hp.1 quiet m,hp.2.1 quiet m⟩
  have ex : Hit (p quiet i) x (6*|x|) ∨ Hit (p quiet j) x (6*|x|) := by
    by_contra! no
    have c := chase hp hg hr hx ij D0 le_rfl
      (fun ⟨t,a,b,e⟩ => no.1 ⟨t,⟨a,b.le⟩,e⟩) (fun ⟨t,a,b,e⟩ => no.2 ⟨t,⟨a,b.le⟩,e⟩)
    rw [sub_self] at c
    exact no.2 ⟨_,⟨D0,le_rfl⟩,sub_eq_zero.mp (abs_nonpos_iff.mp c)⟩
  by_cases hi : Hit (p quiet i) x (6*|x|)
  · obtain ⟨s,hs,es,ms⟩ := first (path i) hi
    by_cases hj : HitB (p quiet j) x s
    · obtain ⟨w,w0,ws,ew⟩ := hj
      obtain ⟨t,ht,et,mt⟩ := first (path j) (show Hit (p quiet j) x w from ⟨w,⟨w0,le_rfl⟩,ew⟩)
      exact ⟨t,ht.1,by linarith [ht.2,hs.2],Or.inr et,
        fun ⟨r,a,b,e⟩ => ms r a (by linarith [ht.2]) e, fun ⟨r,a,b,e⟩ => mt r a b e⟩
    · exact ⟨s,hs.1,hs.2,Or.inl es,fun ⟨r,a,b,e⟩ => ms r a b e,hj⟩
  · obtain ⟨t,ht,et,mt⟩ := first (path j) (ex.resolve_left hi)
    exact ⟨t,ht.1,ht.2,Or.inr et,fun ⟨r,a,b,e⟩ => hi ⟨r,⟨a,b.le.trans ht.2⟩,e⟩,
      fun ⟨r,a,b,e⟩ => mt r a b e⟩

def Delay (f : ℝ → ℝ) (x a : ℝ) : Prop :=
  ∀ t, 0 ≤ t → x ≤ |f t| → |f t| + 2*a ≤ t

theorem Delay.mono {f : ℝ → ℝ} {x y a : ℝ} (h : Delay f x a) (le : x ≤ y) :
    Delay f y a := fun t ht hy => h t ht (le.trans hy)

-- A past prefix ending at time u supplies delay on all larger radii.
theorem reserve {f : ℝ → ℝ} {u y a : ℝ} (hf : PathOK f) (hy : 0 < y) (hu : 0 ≤ u)
    (hm : ∀ s ∈ Icc 0 u, |f s| ≤ y) (slack : |f u| + 2*a ≤ u) :
    Delay f (1001/1000*y) a := by
  intro t ht big

  have ut : u ≤ t := by
    by_contra! h
    linarith [hm t ⟨ht,h.le⟩]
  have v := abs_le.mp (hf.2 u t hu ut)
  rw [← le_sub_iff_add_le]
  apply abs_le.mpr; constructor <;> linarith [le_abs_self (f u),neg_le_abs (f u)]

theorem below {f : ℝ → ℝ} {x t : ℝ} (hf : PathOK f) (hx : 0 < x)
    (ht : 0 ≤ t) (none : ∀ s, 0 ≤ s → s < t → f s ≠ x) : f t ≤ x := by
  by_contra! h
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht (hf.cont t)
    (show x ∈ Icc (f 0) (f t) from ⟨by rw [hf.1]; exact hx.le,h.le⟩)
  exact none s hs.1 (lt_of_le_of_ne hs.2 (by rintro rfl; linarith)) eq

theorem flip {f : ℝ → ℝ} (hf : PathOK f) : PathOK (fun t => - f t) := by
  refine ⟨by simp [hf.1],fun s t hs st => ?_⟩
  dsimp
  rw [neg_sub_neg, abs_sub_comm]
  exact hf.2 s t hs st

theorem swept {f : ℝ → ℝ} {x a u : ℝ}
    (hf : PathOK f) (hx : 0 < x) (hu : 0 ≤ u)
    (before : ∀ t ∈ Icc 0 u, f t ≤ x)
    (touch : Hit f (-x) u) (endp : 0 < f u) (hd : Delay f x a) :
    ∃ y, x ≤ y ∧ a+y ≤ (u - f u)/2 ∧
      (∀ s ∈ Icc 0 u, |f s| ≤ y) ∧ Delay f (1001/1000*y) (a+y) := by
  obtain ⟨s,hs,es⟩ := touch
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (show (Icc 0 u).Nonempty from ⟨s,hs⟩) (hf.cont u)
  have low : f r ≤ f s := hm hs
  have xy : x ≤ -f r := by linarith
  have hh := hd r hr.1 (by linarith [neg_le_abs (f r)])
  have vv := abs_le.mp (hf.2 r u hr.1 hr.2)
  have pay : a + -f r ≤ (u - f u)/2 := by linarith [neg_le_abs (f r)]
  have b : ∀ t ∈ Icc 0 u, |f t| ≤ -f r := by
    intro t ht
    have lo : f r ≤ f t := hm ht
    exact abs_le.mpr ⟨by linarith, (before t ht).trans xy⟩
  refine ⟨_,xy,pay,b,reserve hf (hx.trans_le xy) hu b ?_⟩
  rw [abs_of_pos (endp)]
  linarith


theorem earlyAux {f : ℝ → ℝ} {x a u : ℝ} (hf : PathOK f)
    (hx : 0 < x) (hd : Delay f x a) (hu : u ∈ Icc 0 (26/5*x)) (eq : f u = x)
    (hn : ∀ t, 0 ≤ t → t < u → f t ≠ x) (ht : Hit f (-x) u) :
    ∃ y, x ≤ y ∧ a+y ≤ 21/10*x ∧ Delay f (1001/1000*y) (a+y) := by
  have upper : ∀ t ∈ Icc 0 u, f t ≤ x :=
    fun t h => below hf hx h.1 (fun s hs st => hn s hs (st.trans_le h.2))
  obtain ⟨y,hy,pay,_,res⟩ := swept hf hx hu.1 upper ht (by linarith) hd
  exact ⟨y,hy,by linarith [hu.2],res⟩

theorem early {f : ℝ → ℝ} {x a : ℝ} (hf : PathOK f)
    (hx : 0 < x) (hd : Delay f x a)
    (h1 : Hit f x (26/5*x)) (h2 : Hit f (-x) (26/5*x)) :
    ∃ y, x ≤ y ∧ a+y ≤ 21/10*x ∧ Delay f (1001/1000*y) (a+y) := by
  obtain ⟨s,hs,es,ns⟩ := first hf h1
  obtain ⟨t,ht,et,nt⟩ := first hf h2
  rcases le_total t s with le | le
  · exact earlyAux hf hx hd hs es ns ⟨t,⟨ht.1,le⟩,et⟩
  · have h := earlyAux (flip hf) hx (a := a) (by simpa [Delay] using hd) ht
      (by linarith) (by
        intro r hr rt
        exact fun e => nt r hr rt (by linarith))
      ⟨s,⟨hs.1,le⟩,by linarith⟩
    simpa [Delay] using h

/-- Spends at most `K`, and keeps a delay of at least `k` afterwards. -/
def Late (f : ℝ → ℝ) (x a K k y : ℝ) : Prop :=
  x ≤ y ∧ a+y ≤ K ∧ Delay f (1001/1000*y) (a+y) ∧ Delay f (1001/1000*y) k

theorem lateAux {f : ℝ → ℝ} {x a u K : ℝ} (hf : PathOK f) (hx : 0 < x)
    (hd : Delay f x a) (u0 : 0 ≤ u) (hn : ¬HitB f x u) (ht : Hit f (-x) u)
    (pos : 0 < f u) (cost : u - f u ≤ 2*K) : ∃ y, Late f x a K ((u-x)/2) y := by
  have upper : ∀ t ∈ Icc 0 u, f t ≤ x :=
    fun t h => below hf hx h.1 (fun s hs st e => hn ⟨s,hs,st.trans_le h.2,e⟩)
  have last := upper u ⟨u0,le_rfl⟩
  obtain ⟨y,hy,pay,b,res⟩ := swept hf hx u0 upper ht pos hd
  refine ⟨y,hy,by linarith,res,reserve hf (hx.trans_le hy) u0 b ?_⟩
  rw [abs_of_pos pos]
  linarith

theorem late {f : ℝ → ℝ} {x a z u d : ℝ} (hf : PathOK f) (hx : 0 < x)
    (hd : Delay f x a) (sign : z = x ∨ z = -x) (u0 : 0 ≤ u)
    (hn : ¬HitB f z u) (ht : Hit f (-z) u) (dx : d < x)
    (nearby : |f u - z| ≤ d) : ∃ y, Late f x a ((u-x+d)/2) ((u-x)/2) y := by
  rcases sign with rfl|rfl
  · have low := (abs_le.mp nearby).1
    exact lateAux hf hx hd u0 hn ht (by linarith) (by linarith)
  · rw [neg_neg] at ht
    have up := (abs_le.mp nearby).2
    have hh := lateAux (flip hf) hx (a := a) (K := (u-x+d)/2) (by simpa [Delay] using hd) u0
      (by simpa [HitB,neg_eq_iff_eq_neg] using hn)
      (by simpa [Hit] using ht) (by linarith) (by linarith)
    simpa [Late, Delay] using hh

theorem quartic (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    256*a*y^3 ≤ 27*(a+y)^4 := by
  have h : 0 ≤ (3*a-y)^2 * (3*a^2+14*a*y+27*y^2) := by positivity
  linarith only [h]

noncomputable def wt (x a : ℝ) := a + x/1000

def Valid (f : ℝ → ℝ) (x a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 3*x ∧ Delay f x a

def Bound (n : ℕ) (f g h : ℝ → ℝ) : Prop :=
  ∀ (x a b c : ℝ), 1 ≤ x → Valid f x a → Valid g x b → Valid h x c →
    (1+(n:ℝ)/1000) * wt x a * wt x b * wt x c ≤ 64*x^3

theorem Bound.swap {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h) : Bound n g f h := by
  intro x a b c hx ha hb hc
  linarith only [d x b a c hx hb ha hc]

theorem Bound.rot {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h) : Bound n g h f := by
  intro x a b c hx ha hb hc
  linarith only [d x c a b hx hc ha hb]

theorem Valid.up {f : ℝ → ℝ} {x a y : ℝ} (ha : Valid f x a) (le : x ≤ y) :
    Valid f y a :=
  ⟨ha.1,by linarith [ha.2.1],ha.2.2.mono le⟩

def Goal (n : ℕ) (x a b c : ℝ) : Prop :=
  (1+((n+1:ℕ):ℝ)/1000) * wt x a * wt x b * wt x c ≤ 64*x^3

/-- General step: `f` extends its radius to `y` within budget `K x`, `g` gains a factor `L`. -/
theorem advance {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c y b' K L : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c) (hy : x ≤ y)
    (pay : a+y ≤ K*x) (gain : L * wt x b ≤ wt (1001/1000*y) b')
    (_lp : 0 < L) (_kp : 0 < K) (k3 : K ≤ 3)
    (mode : 27*(1001/1000)*(1001/1000)^3*(K+1/1000)^3 ≤ 256*L)
    (ra : Delay f (1001/1000*y) (a+y)) (rb : Valid g (1001/1000*y) b') :
    Goal n x a b c := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have up : x ≤ 1001/1000*y := by linarith
  have pa := ha.1
  have pb := hb.1
  have pc := hc.1
  have kx : K*x ≤ 3*x := mul_le_mul_of_nonneg_right k3 xp.le
  have aa : Valid f (1001/1000*y) (a+y) :=
    ⟨by linarith,by linarith,ra⟩
  have next := d _ _ _ _ (hx.trans up) aa rb (hc.up up)
  have qa := quartic (wt x a) y (by unfold wt; positivity) yp.le
  have qa' : (wt x a + y)^3 ≤ ((K+1/1000)*x)^3 := by
    apply pow_le_pow_left₀ (by unfold wt; positivity)
    unfold wt
    linarith
  have ub : 256*wt x a*y^3 ≤ 27 * wt (1001/1000*y) (a+y) * ((K+1/1000)*x)^3 := by
    apply qa.trans
    rw [pow_succ' _ 3, ← mul_assoc]
    exact mul_le_mul (by unfold wt; linarith) qa' (by unfold wt; positivity) (by unfold wt; positivity)
  have compare : (1001/1000)*wt x a*(1001/1000*y)^3 ≤
      wt (1001/1000*y) (a+y)*L*x^3 := by
    have pos : 0 ≤ wt (1001/1000*y) (a+y)*x^3 := by unfold wt; positivity
    have m := mul_le_mul_of_nonneg_right mode pos
    have ub' := mul_le_mul_of_nonneg_left ub (show (0:ℝ) ≤ (1001/1000)*(1001/1000)^3 by norm_num)
    linarith only [m,ub']
  have scale : 1+((n+1:ℕ):ℝ)/1000 ≤ (1+(n:ℝ)/1000)*(1001/1000) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have cp : wt x c ≤ wt (1001/1000*y) c := by unfold wt; linarith
  unfold Goal
  apply le_of_mul_le_mul_right _ (show 0 < (1001/1000*y)^3 by positivity)
  calc
    _ ≤ (1+(n:ℝ)/1000)*(1001/1000) * wt x a * wt x b * wt x c * (1001/1000*y)^3 := by
      gcongr
      all_goals unfold wt; positivity
    _ = (1+(n:ℝ)/1000)*((1001/1000)*wt x a*(1001/1000*y)^3) * wt x b * wt x c := by ring
    _ ≤ (1+(n:ℝ)/1000)*(wt (1001/1000*y) (a+y)*L*x^3) * wt x b * wt x c := by
      gcongr
      all_goals unfold wt; positivity
    _ = (1+(n:ℝ)/1000)*wt (1001/1000*y) (a+y)*(L * wt x b)*wt x c*x^3 := by ring
    _ ≤ (1+(n:ℝ)/1000)*wt (1001/1000*y) (a+y)*wt (1001/1000*y) b'*wt (1001/1000*y) c*x^3 := by
      have := rb.1
      gcongr
      all_goals unfold wt; positivity
    _ ≤ 64*(1001/1000*y)^3*x^3 := mul_le_mul_of_nonneg_right next (by positivity)
    _ = _ := by ring

theorem goalSwap {n : ℕ} {x a b c : ℝ} (w : Goal n x b a c) : Goal n x a b c := by
  unfold Goal at *
  linarith only [w]

theorem oneStep {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c) (hf : PathOK f)
    (both : Hit f x (26/5*x) ∧ Hit f (-x) (26/5*x)) : Goal n x a b c := by
  obtain ⟨y,hy,pay,r⟩ := early hf (by linarith) ha.2.2 both.1 both.2
  exact advance d hx ha hb hc hy pay (L := 1) (b' := b)
    (by unfold wt; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    r (hb.up (by linarith))

/-- Two robots close to the target: `k x` is the budget of the first one, `5x/2` of the second. -/
theorem twoStep {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c y z k : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c) (k1 : 21/10 ≤ k) (k2 : k ≤ 5/2)
    (u : Late f x a (k*x) (k*x) y) (v : Late g x b (5/2*x) (k*x) z) :
    Goal n x a b c := by
  have xp : 0 < x := by linarith
  have h1 := u.1
  have h2 := v.1
  have h3 := v.2.1
  have h4 := u.2.1
  have kx : k*x ≤ 5/2*x := mul_le_mul_of_nonneg_right k2 xp.le
  have kx0 : 0 ≤ k*x := by positivity
  rcases le_total z y with le | le
  · have pos : (0:ℝ) < 1501/1000 := by norm_num
    refine advance d hx ha hb hc h1 u.2.1 (L := k/(1501/1000)) (b' := k*x)
      ?_ (by positivity) (by linarith) (by linarith) ?_ u.2.2.1
      ⟨kx0,by linarith,v.2.2.2.mono (by linarith)⟩
    · have hb' : wt x b ≤ 1501/1000*x := by unfold wt; linarith
      calc k/(1501/1000) * wt x b ≤ k/(1501/1000) * (1501/1000*x) := by gcongr
        _ = k*x := by ring
        _ ≤ _ := by unfold wt; linarith
    · have sq : (k+1/1000)^2 ≤ (2501/1000)^2 := by
        apply pow_le_pow_left₀ (by linarith); linarith
      have t : (k+1/1000)^3 ≤ (2501/1000)^2*(k+1/1000) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right sq (by linarith)
      linarith
  · have q : 0 < k - 999/1000 := by linarith
    apply goalSwap
    refine advance d.swap hx hb ha hc h2 v.2.1 (L := k/(k-999/1000)) (b' := k*x)
      ?_ (by positivity) (by norm_num) (by norm_num) ?_ v.2.2.1
      ⟨kx0,by linarith,u.2.2.2.mono (by linarith)⟩
    · have ha' : wt x a ≤ (k-999/1000)*x := by unfold wt; linarith
      calc k/(k-999/1000) * wt x a ≤ k/(k-999/1000) * ((k-999/1000)*x) := by gcongr
        _ = k*x := by rw [← mul_assoc, div_mul_cancel₀ _ q.ne']
        _ ≤ _ := by unfold wt; linarith
    · rw [show 256*(k/(k-999/1000)) = 256*k/(k-999/1000) by ring, le_div_iff₀ q]
      linarith

theorem goalRot {n : ℕ} {x a b c : ℝ} (w : Goal n x b c a) : Goal n x a b c := by
  unfold Goal at *
  linarith only [w]

def Dual (f : ℝ → ℝ) (x : ℝ) : Prop := Hit f x (26/5*x) ∧ Hit f (-x) (26/5*x)

def Across (f g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ z, (z = x ∨ z = -x) ∧ ¬Hit f z (26/5*x) ∧ ¬Hit g z (26/5*x) ∧
       Hit f (-z) (26/5*x) ∧ Hit g (-z) (26/5*x)

/-- The case where `i` reaches `z` first. -/
theorem sharedAux {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ x) {i j : Robot} (ij : i ≠ j)
    {k : Robot} {n : ℕ} (d : Bound n (p quiet i) (p quiet j) (p quiet k))
    {a b c : ℝ} (ha : Valid (p quiet i) x a)
    (hb : Valid (p quiet j) x b) (hc : Valid (p quiet k) x c)
    {z u : ℝ} (sign : z = x ∨ z = -x) (ez : |z| = x)
    (ni : ¬Hit (p quiet i) z (26/5*x))
    (hi : Hit (p quiet i) (-z) (26/5*x)) (hj : Hit (p quiet j) (-z) (26/5*x))
    (u0 : 0 ≤ u) (uD : u ≤ 6*|z|) (at_ : p quiet i u = z)
    (bi : ¬HitB (p quiet i) z u) (bj : ¬HitB (p quiet j) z u) : Goal n x a b c := by
  have xp : 0 < x := by linarith
  have path : ∀ m, PathOK (p quiet m) := fun m => ⟨hp.1 quiet m,hp.2.1 quiet m⟩
  have near := chase hp hg hr (x := z) (by linarith) ij u0 uD bi bj
  rw [ez] at near uD
  have uT : 26/5*x < u := by
    by_contra! h
    exact ni ⟨u,⟨u0,h⟩,at_⟩
  have grow : ∀ m, Hit (p quiet m) (-z) (26/5*x) → Hit (p quiet m) (-z) u :=
    fun m ⟨t,ht,e⟩ => ⟨t,⟨ht.1,ht.2.trans uT.le⟩,e⟩
  obtain ⟨y,v⟩ := late (path i) xp ha.2.2 sign u0 bi (grow i hi) (d := 0) xp (by rw [at_]; simp)
  obtain ⟨t,w⟩ := late (path j) xp hb.2.2 sign u0 bj (grow j hj) (d := 6*x-u) (by linarith) near
  have e1 : (u-x+0)/2 = ((u/x-1)/2)*x := by field_simp; ring
  have e2 : (u-x)/2 = ((u/x-1)/2)*x := by field_simp
  have e3 : (u-x+(6*x-u))/2 = 5/2*x := by ring
  rw [e1,e2] at v
  rw [e2,e3] at w
  have l1 : 26/5 ≤ u/x := by rw [le_div_iff₀ xp]; exact uT.le
  have l2 : u/x ≤ 6 := by rw [div_le_iff₀ xp]; exact uD
  exact (twoStep d hx ha hb hc (by linarith) (by linarith) v w)

theorem shared {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ x) {i j : Robot} (ij : i ≠ j)
    {k : Robot} {n : ℕ} (d : Bound n (p quiet i) (p quiet j) (p quiet k))
    {a b c : ℝ} (ha : Valid (p quiet i) x a)
    (hb : Valid (p quiet j) x b) (hc : Valid (p quiet k) x c)
    (w : Across (p quiet i) (p quiet j) x) : Goal n x a b c := by
  obtain ⟨z,sign,ni,nj,hi,hj⟩ := w
  have ez : |z| = x := by
    have xp : 0 < x := by linarith
    rcases sign with e|e <;> rw [e] <;> simp [abs_of_pos xp]
  obtain ⟨u,u0,uD,hit,bi,bj⟩ := meet hp hg hr (x := z) (by linarith) ij
  rcases hit with e | e
  · exact sharedAux hp hg hr hx ij d ha hb hc sign ez ni hi hj u0 uD e bi bj
  · exact goalSwap (sharedAux hp hg hr hx ij.symm d.swap hb ha hc sign ez nj hj hi u0 uD e bj bi)

/-- If neither `i` nor `j` has met `x` by time `26/5 |x|`, `i` is already close to it. -/
theorem deadline {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ |x|) {i j : Robot} (ij : i ≠ j)
    (hi : ¬Hit (p quiet i) x (26/5*|x|)) (hj : ¬Hit (p quiet j) x (26/5*|x|)) :
    |p quiet i (26/5*|x|) - x| ≤ 4/5*|x| := by
  have h := chase hp hg hr hx ij.symm (u := 26/5*|x|) (by positivity) (by linarith)
    (fun ⟨t,a,b,e⟩ => hj ⟨t,⟨a,b.le⟩,e⟩) (fun ⟨t,a,b,e⟩ => hi ⟨t,⟨a,b.le⟩,e⟩)
  linarith

-- A robot that has seen neither endpoint must be too far from at least
-- one of them. Both others must already have visited that endpoint.
theorem cover {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {x : ℝ} (hx : 1 ≤ x) {i j k : Robot} (ij : i ≠ j) (ik : i ≠ k) :
    Hit (p quiet i) x (26/5*x) ∨ Hit (p quiet i) (-x) (26/5*x) ∨
    (Hit (p quiet j) x (26/5*x) ∧ Hit (p quiet k) x (26/5*x)) ∨
    (Hit (p quiet j) (-x) (26/5*x) ∧ Hit (p quiet k) (-x) (26/5*x)) := by
  have xp : 0 < x := by linarith
  by_cases pos : 0 ≤ p quiet i (26/5*x)
  · by_cases hit : Hit (p quiet i) (-x) (26/5*x)
    · exact Or.inr (Or.inl hit)
    have force : ∀ m, i ≠ m → Hit (p quiet m) (-x) (26/5*x) := by
      intro m im
      by_contra none
      have eq : |-x| = x := by simp [abs_of_pos xp]
      have h := deadline hp hg hr (x := -x) (by linarith) im (by rwa [eq]) (by rwa [eq])
      rw [eq] at h
      linarith [(abs_le.mp h).2]
    exact Or.inr (Or.inr (Or.inr ⟨force j ij,force k ik⟩))
  · by_cases hit : Hit (p quiet i) x (26/5*x)
    · exact Or.inl hit
    have force : ∀ m, i ≠ m → Hit (p quiet m) x (26/5*x) := by
      intro m im
      by_contra none
      have eq := abs_of_pos xp
      have h := deadline hp hg hr (x := x) (by linarith) im (by rwa [eq]) (by rwa [eq])
      rw [eq] at h
      linarith [(abs_le.mp h).1]
    exact Or.inr (Or.inr (Or.inl ⟨force j ij,force k ik⟩))

theorem sameSide {x : ℝ} {f g : ℝ → ℝ} (nf : ¬Dual f x) (ng : ¬Dual g x)
    (h : (Hit f x (26/5*x) ∧ Hit g x (26/5*x)) ∨ (Hit f (-x) (26/5*x) ∧ Hit g (-x) (26/5*x))) :
    Across f g x := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨-x, Or.inr rfl, fun e => nf ⟨u,e⟩,fun e => ng ⟨v,e⟩,?_⟩
    rw [neg_neg]
    exact ⟨u,v⟩
  · exact ⟨x, Or.inl rfl, fun e => nf ⟨e,u⟩,fun e => ng ⟨e,v⟩,u,v⟩

theorem improve {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R)
    (hr : R ≤ 6) {n : ℕ}
    (d : Bound n (p quiet 0) (p quiet 1) (p quiet 2)) :
    Bound (n+1) (p quiet 0) (p quiet 1) (p quiet 2) := by
  intro x a b c hx ha hb hc
  have path : ∀ m, PathOK (p quiet m) := fun m => ⟨hp.1 quiet m,hp.2.1 quiet m⟩
  by_cases u : Dual (p quiet 0) x
  · exact oneStep d hx ha hb hc (path 0) u
  by_cases v : Dual (p quiet 1) x
  · exact goalRot (oneStep d.rot hx hb hc ha (path 1) v)
  by_cases w : Dual (p quiet 2) x
  · exact goalRot (goalRot (oneStep d.rot.rot hx hc ha hb (path 2) w))
  have p0 := cover hp hg hr hx (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have p1 := cover hp hg hr hx (i := 1) (j := 2) (k := 0) (by decide) (by decide)
  have p2 := cover hp hg hr hx (i := 2) (j := 0) (k := 1) (by decide) (by decide)
  by_cases ab : Across (p quiet 0) (p quiet 1) x
  · exact shared hp hg hr hx (by decide) d ha hb hc ab
  by_cases bc : Across (p quiet 1) (p quiet 2) x
  · exact goalRot (shared hp hg hr hx (by decide) d.rot hb hc ha bc)
  have ca : Across (p quiet 2) (p quiet 0) x := by
    apply sameSide w u
    have h1 := mt (sameSide u v) ab
    have h2 := mt (sameSide v w) bc
    grind
  exact goalRot (goalRot (shared hp hg hr hx (by decide) d.rot.rot hc ha hb ca))


theorem initial (f g h : ℝ → ℝ) : Bound 0 f g h := by
  intro x a b c hx ha hb hc
  have pa := ha.1
  have pb := hb.1
  have pc := hc.1
  have xp : 0 < x := by linarith
  unfold wt
  simp only [Nat.cast_zero, zero_div, add_zero, one_mul]
  calc
    _ ≤ (4*x)*(4*x)*(4*x) := by
      gcongr <;> linarith [ha.2.1,hb.2.1,hc.2.1]
    _ = 64*x^3 := by ring

theorem free {f : ℝ → ℝ} (hf : PathOK f) : Valid f 1 0 := by
  refine ⟨le_rfl,by norm_num,fun t ht _ => ?_⟩
  simpa [hf.1] using hf.2 0 t le_rfl ht

theorem six_core {p : Plan} {R : ℝ} (hp : Calm p) (hg : Reached p R) : 6 ≤ R := by
  by_contra! hr
  have all : ∀ n : ℕ, Bound n (p quiet 0) (p quiet 1) (p quiet 2) := by
    intro n
    induction n with
    | zero => exact initial _ _ _
    | succ n ih => exact improve hp hg hr.le ih
  have ok : ∀ i, Valid (p quiet i) 1 0 :=
    fun i => free ⟨hp.1 quiet i,hp.2.1 quiet i⟩
  have contradiction := all 100000000000000 1 0 0 0 le_rfl (ok 0) (ok 1) (ok 2)
  norm_num [wt] at contradiction

/-- The same bound when only a silent faulty robot has to be playable. -/
theorem six_weak : ∀ (p : Plan) (R : ℝ), Calm p → 0 ≤ R → Guarantees p R → 6 ≤ R :=
  fun _ _ hp hR hg => six_core hp (reached_of_guarantees hp hR hg)

/-- Byzantine search: if the target is always identified by time `R * |x|`, then `6 ≤ R`. -/
theorem six : ∀ (p : Plan) (R : ℝ), Protocol p → 0 ≤ R → Guarantees p R → 6 ≤ R :=
  fun p R hp => six_weak p R (Protocol.calm hp)

/-- Evacuation of three robots, one of which may stay silent: the ratio is at least 6. -/
theorem six_evacuation : ∀ (p : Plan) (R : ℝ), Calm p → Evacuates p R → 6 ≤ R :=
  fun _ _ hp he => six_core hp he.reached

end ThreeRobots
