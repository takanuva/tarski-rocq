(******************************************************************************)
(*      Copyright (c) 2026 - Paulo Torrens <paulotorrens AT gnu DOT org>      *)
(******************************************************************************)

From Coq Require Import Hurkens.
From Local Require Import Tarski.

Theorem no_self_reference:
  forall U: universe,
  forall FALSE: U,
  T FALSE = False ->
  ~exists u: U, T u = U.
Proof.
  (* We may derive Hurkens' paradox. *)
  intros U FALSE T_FALSE (u, ?H); simpl.
  Generic.paradox h.
  (* *)
  - exact U.
  (* *)
  - exact T.
  (* *)
  - exact PI.
  (* *)
  - intros v f g.
    now rewrite T_PI.
  (* *)
  - intros v f g x.
    now rewrite T_PI in g.
  (* *)
  - intros f.
    apply PI with u.
    rewrite H.
    exact f.
  (* *)
  - simpl; intros f g.
    rewrite T_PI, H; simpl.
    unfold eq_rec_r; simpl.
    exact g.
  (* *)
  - simpl; intros f.
    rewrite T_PI, H; simpl.
    unfold eq_rec_r; simpl.
    intros g.
    exact g.
  (* *)
  - exact u.
  (* *)
  - rewrite H.
    exact T.
  (* *)
  - rewrite H.
    unfold eq_rect_r; simpl.
    exact PI.
  (* *)
  - rewrite H.
    exact PI.
  (* *)
  - rewrite H.
    exact FALSE.
  (* *)
  - rewrite H in h; simpl in h.
    unfold eq_rect_r, eq_rec_r in h; simpl in h.
    now rewrite T_FALSE in h.
  (* *)
  - simpl; intros v f g x.
    rewrite T_PI; simpl.
    unfold eq_rec_r; simpl.
    reflexivity.
  (* *)
  - simpl; intros f g x.
    rewrite T_PI; simpl.
    unfold eq_rec_r; simpl.
    rewrite H; simpl.
    unfold EqdepFacts.internal_eq_rew_r_dep; simpl.
    reflexivity.
  (* *)
  - simpl.
    rewrite H; simpl.
    unfold EqdepFacts.internal_eq_rew_r_dep; simpl.
    unfold eq_rect_r, eq_rec_r; simpl.
    intros v f g.
    rewrite T_PI.
    exact g.
  (* *)
  - simpl.
    rewrite H; simpl.
    unfold EqdepFacts.internal_eq_rew_r_dep; simpl.
    unfold eq_rect_r, eq_rec_r; simpl.
    intros v f g.
    rewrite T_PI in g.
    exact g.
  (* *)
  - simpl.
    rewrite H; simpl.
    unfold eq_rect_r, eq_rec_r; simpl.
    intros v f g.
    rewrite T_PI.
    exact g.
  (* *)
  - rewrite H; simpl.
    unfold eq_rect_r, eq_rec_r; simpl.
    intros v f g.
    rewrite T_PI in g.
    exact g.
Qed.
