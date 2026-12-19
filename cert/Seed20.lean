import Projection
namespace Bag
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
private theorem bisect (x : Bool) (l : x = false → False) (r : x = true → False) : False := by
  cases x
  · exact l rfl
  · exact r rfl

private theorem local3 : ∀ x0 x1 x2 : Bool,
    [x0,x1,x2].count true = 2 →
    (x0 = false → x1 = false → False) ∧
    (x0 = false → x2 = false → False) ∧
    (x1 = false → x2 = false → False) ∧
    (x0 = true → x1 = true → x2 = true → False) := by decide

private theorem local4 : ∀ x0 x1 x2 x3 : Bool,
    [x0,x1].count true = [x2,x3].count true →
    (x0 = false → x1 = false → x2 = true → False) ∧
    (x0 = true → x1 = true → x2 = false → False) ∧
    (x0 = false → x1 = false → x3 = true → False) ∧
    (x0 = true → x1 = true → x3 = false → False) ∧
    (x0 = false → x2 = true → x3 = true → False) ∧
    (x0 = true → x2 = false → x3 = false → False) ∧
    (x1 = false → x2 = true → x3 = true → False) ∧
    (x1 = true → x2 = false → x3 = false → False) := by decide

private theorem cut4 : ∀ x0 x1 x2 x3 : Bool,
    [x0,x1,x2,x3].contains true = true →
    (x0 = false → x1 = false → x2 = false → x3 = false → False) := by
  intros
  subst_vars
  contradiction

private theorem cut5 : ∀ x0 x1 x2 x3 x4 : Bool,
    [x0,x1,x2,x3,x4].contains true = true →
    (x0 = false → x1 = false → x2 = false → x3 = false → x4 = false → False) := by
  intros
  subst_vars
  contradiction

private theorem cut6 : ∀ x0 x1 x2 x3 x4 x5 : Bool,
    [x0,x1,x2,x3,x4,x5].contains true = true →
    (x0 = false → x1 = false → x2 = false → x3 = false → x4 = false → x5 = false → False) := by
  intros
  subst_vars
  contradiction

private theorem cut8 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
    [x0,x1,x2,x3,x4,x5,x6,x7].contains true = true →
    (x0 = false → x1 = false → x2 = false → x3 = false → x4 = false → x5 = false → x6 = false → x7 = false → False) := by
  intros
  subst_vars
  contradiction

def pairs20 : List Pair := [(1, 6), (3, 8), (10, 11), (14, 19)]
def outside20 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Bool) : List Marked := [
  ((0,3), x0),
  ((0,4), x1),
  ((0,10), x2),
  ((1,5), x3),
  ((1,16), x4),
  ((2,4), x5),
  ((2,7), x6),
  ((2,9), x7),
  ((3,7), x8),
  ((4,5), x9),
  ((5,8), x10),
  ((6,7), x11),
  ((6,18), x12),
  ((8,9), x13),
  ((9,11), x14),
  ((10,15), x15),
  ((11,12), x16),
  ((12,17), x17),
  ((12,19), x18),
  ((13,15), x19),
  ((13,17), x20),
  ((13,18), x21),
  ((14,15), x22),
  ((14,16), x23),
  ((16,17), x24),
  ((18,19), x25)]

private theorem impossible (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Bool)
    (g : Necessary 20 pairs20 (outside20 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25)) : False := by
  have d0 := local3 x0 x1 x2 (g.single 0 (by decide) (by decide))
  have d2 := local3 x5 x6 x7 (g.single 2 (by decide) (by decide))
  have d4 := local3 x1 x5 x9 (g.single 4 (by decide) (by decide))
  have d5 := local3 x3 x9 x10 (g.single 5 (by decide) (by decide))
  have d7 := local3 x6 x8 x11 (g.single 7 (by decide) (by decide))
  have d9 := local3 x7 x13 x14 (g.single 9 (by decide) (by decide))
  have d12 := local3 x16 x17 x18 (g.single 12 (by decide) (by decide))
  have d13 := local3 x19 x20 x21 (g.single 13 (by decide) (by decide))
  have d15 := local3 x15 x19 x22 (g.single 15 (by decide) (by decide))
  have d16 := local3 x4 x23 x24 (g.single 16 (by decide) (by decide))
  have d17 := local3 x17 x20 x24 (g.single 17 (by decide) (by decide))
  have d18 := local3 x12 x21 x25 (g.single 18 (by decide) (by decide))
  have b1 := local4 x3 x4 x11 x12 (g.balance (1,6) (by decide) (by decide))
  have z1 := cut4 x3 x4 x11 x12
    (g.cut [1,6] 1 (by decide) 0 (by decide) (by decide) (by decide))
  have b3 := local4 x0 x8 x10 x13 (g.balance (3,8) (by decide) (by decide))
  have z3 := cut4 x0 x8 x10 x13
    (g.cut [3,8] 3 (by decide) 0 (by decide) (by decide) (by decide))
  have b10 := local4 x2 x15 x14 x16 (g.balance (10,11) (by decide) (by decide))
  have z10 := cut4 x2 x14 x15 x16
    (g.cut [10,11] 10 (by decide) 0 (by decide) (by decide) (by decide))
  have b14 := local4 x22 x23 x18 x25 (g.balance (14,19) (by decide) (by decide))
  have z14 := cut4 x18 x22 x23 x25
    (g.cut [14,19] 14 (by decide) 0 (by decide) (by decide) (by decide))
  have c0 := cut6 x0 x4 x6 x9 x12 x13
    (g.cut [0, 2, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c1 := cut5 x0 x5 x10 x11 x14
    (g.cut [0, 1, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] 0 (by decide) 2 (by decide) (by decide) (by decide))
  have c2 := cut6 x0 x6 x9 x13 x15 x16
    (g.cut [0, 2, 4, 9, 10, 11] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c3 := cut8 x0 x6 x9 x13 x17 x19 x23 x25
    (g.cut [0, 2, 4, 9, 10, 11, 12, 14, 15, 19] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c4 := cut8 x0 x6 x9 x13 x18 x21 x22 x24
    (g.cut [0, 2, 4, 9, 10, 11, 12, 13, 15, 17] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c5 := cut6 x1 x4 x7 x8 x10 x12
    (g.cut [0, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c6 := cut6 x1 x7 x8 x10 x15 x16
    (g.cut [0, 3, 8, 9, 10, 11] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c7 := cut8 x1 x7 x8 x10 x17 x19 x23 x25
    (g.cut [0, 3, 8, 9, 10, 11, 12, 14, 15, 19] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c8 := cut8 x1 x7 x8 x10 x18 x21 x22 x24
    (g.cut [0, 3, 8, 9, 10, 11, 12, 13, 15, 17] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c9 := cut5 x2 x3 x5 x8 x13
    (g.cut [0, 3, 4, 5, 8] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c10 := cut4 x2 x3 x11 x14
    (g.cut [0, 2, 3, 4, 5, 7, 8, 9] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c11 := cut4 x2 x4 x12 x14
    (g.cut [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 0 (by decide) 10 (by decide) (by decide) (by decide))
  have c12 := cut6 x2 x14 x17 x19 x23 x25
    (g.cut [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 16, 17, 18] 0 (by decide) 10 (by decide) (by decide) (by decide))
  have c13 := cut6 x2 x14 x18 x21 x22 x24
    (g.cut [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 18, 19] 0 (by decide) 10 (by decide) (by decide) (by decide))
  have c14 := cut4 x3 x11 x15 x16
    (g.cut [0, 2, 3, 4, 5, 7, 8, 9, 10, 11] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c15 := cut6 x3 x11 x17 x19 x23 x25
    (g.cut [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 19] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c16 := cut6 x3 x11 x18 x21 x22 x24
    (g.cut [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17] 0 (by decide) 1 (by decide) (by decide) (by decide))
  have c17 := cut5 x4 x16 x20 x22 x25
    (g.cut [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18] 0 (by decide) 12 (by decide) (by decide) (by decide))
  have c18 := cut5 x12 x15 x18 x20 x23
    (g.cut [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17] 0 (by decide) 13 (by decide) (by decide) (by decide))
  exact
    (bisect x5 (fun h5 =>
      (bisect x1 (fun h1 =>
        (d4.1 h1 h5)) (fun h1 =>
        (bisect x6 (fun h6 =>
          (d2.1 h5 h6)) (fun h6 =>
          (bisect x7 (fun h7 =>
            (d2.2.1 h5 h7)) (fun h7 =>
            (bisect x9 (fun h9 =>
              (d4.2.2.1 h5 h9)) (fun h9 =>
              (bisect x20 (fun h20 =>
                (bisect x17 (fun h17 =>
                  (d17.1 h17 h20)) (fun h17 =>
                  (bisect x21 (fun h21 =>
                    (d13.2.2.1 h20 h21)) (fun h21 =>
                    (bisect x19 (fun h19 =>
                      (d13.1 h19 h20)) (fun h19 =>
                      (bisect x24 (fun h24 =>
                        (d17.2.2.1 h20 h24)) (fun h24 =>
                        (bisect x2 (fun h2 =>
                          (bisect x0 (fun h0 =>
                            (d0.2.1 h0 h2)) (fun h0 =>
                            (bisect x14 (fun h14 =>
                              (bisect x13 (fun h13 =>
                                (d9.2.2.1 h13 h14)) (fun h13 =>
                                (bisect x16 (fun h16 =>
                                  (bisect x15 (fun h15 =>
                                    (z10 h2 h14 h15 h16)) (fun h15 =>
                                    (b10.2.2.2.2.2.2.2 h15 h14 h16)))) (fun h16 =>
                                  (bisect x15 (fun h15 =>
                                    (b10.2.2.1 h2 h15 h16)) (fun h15 =>
                                    (bisect x18 (fun h18 =>
                                      (bisect x22 (fun h22 =>
                                        (bisect x23 (fun h23 =>
                                          (bisect x25 (fun h25 =>
                                            (z14 h18 h22 h23 h25)) (fun h25 =>
                                            (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                          (bisect x25 (fun h25 =>
                                            (b14.2.2.2.2.2.2.2 h23 h18 h25)) (fun h25 =>
                                            (bisect x4 (fun h4 =>
                                              (bisect x12 (fun h12 =>
                                                (c11 h2 h4 h12 h14)) (fun h12 =>
                                                (d18.2.2.2 h12 h21 h25)))) (fun h4 =>
                                              (d16.2.2.2 h4 h23 h24)))))))) (fun h22 =>
                                        (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                      (d12.2.2.2 h16 h17 h18)))))))))) (fun h14 =>
                              (bisect x16 (fun h16 =>
                                (bisect x13 (fun h13 =>
                                  (bisect x8 (fun h8 =>
                                    (bisect x3 (fun h3 =>
                                      (c9 h2 h3 h5 h8 h13)) (fun h3 =>
                                      (bisect x10 (fun h10 =>
                                        (b3.2.2.2.2.2.1 h0 h10 h13)) (fun h10 =>
                                        (d5.2.2.2 h3 h9 h10)))))) (fun h8 =>
                                    (b3.2.2.2.1 h0 h8 h13)))) (fun h13 =>
                                  (d9.2.2.2 h7 h13 h14)))) (fun h16 =>
                                (b10.2.2.2.2.1 h2 h14 h16)))))))) (fun h2 =>
                          (bisect x0 (fun h0 =>
                            (bisect x10 (fun h10 =>
                              (bisect x3 (fun h3 =>
                                (d5.2.1 h3 h10)) (fun h3 =>
                                (bisect x11 (fun h11 =>
                                  (bisect x14 (fun h14 =>
                                    (c1 h0 h5 h10 h11 h14)) (fun h14 =>
                                    (bisect x4 (fun h4 =>
                                      (bisect x8 (fun h8 =>
                                        (d7.2.2.1 h8 h11)) (fun h8 =>
                                        (bisect x13 (fun h13 =>
                                          (b3.2.2.2.2.2.2.2 h8 h10 h13)) (fun h13 =>
                                          (d9.2.2.2 h7 h13 h14)))))) (fun h4 =>
                                      (b1.2.1 h3 h4 h11)))))) (fun h11 =>
                                  (bisect x8 (fun h8 =>
                                    (bisect x13 (fun h13 =>
                                      (z3 h0 h8 h10 h13)) (fun h13 =>
                                      (b3.2.2.1 h0 h8 h13)))) (fun h8 =>
                                    (d7.2.2.2 h6 h8 h11)))))))) (fun h10 =>
                              (bisect x8 (fun h8 =>
                                (b3.1 h0 h8 h10)) (fun h8 =>
                                (bisect x13 (fun h13 =>
                                  (bisect x14 (fun h14 =>
                                    (d9.2.2.1 h13 h14)) (fun h14 =>
                                    (bisect x3 (fun h3 =>
                                      (bisect x11 (fun h11 =>
                                        (bisect x16 (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (c14 h3 h11 h15 h16)) (fun h15 =>
                                            (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x22 (fun h22 =>
                                                (bisect x4 (fun h4 =>
                                                  (bisect x12 (fun h12 =>
                                                    (z1 h3 h4 h11 h12)) (fun h12 =>
                                                    (b1.2.2.1 h3 h4 h12)))) (fun h4 =>
                                                  (bisect x23 (fun h23 =>
                                                    (bisect x25 (fun h25 =>
                                                      (z14 h18 h22 h23 h25)) (fun h25 =>
                                                      (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))))) (fun h22 =>
                                                (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))))))) (fun h11 =>
                                        (d7.2.2.2 h6 h8 h11)))) (fun h3 =>
                                      (d5.2.2.2 h3 h9 h10)))))) (fun h13 =>
                                  (b3.2.2.2.2.1 h0 h10 h13)))))))) (fun h0 =>
                            (d0.2.2.2 h0 h1 h2)))))))))))))) (fun h20 =>
                (bisect x17 (fun h17 =>
                  (bisect x24 (fun h24 =>
                    (d17.2.1 h17 h24)) (fun h24 =>
                    (bisect x16 (fun h16 =>
                      (d12.1 h16 h17)) (fun h16 =>
                      (bisect x18 (fun h18 =>
                        (d12.2.2.1 h17 h18)) (fun h18 =>
                        (bisect x25 (fun h25 =>
                          (bisect x21 (fun h21 =>
                            (d18.2.2.1 h21 h25)) (fun h21 =>
                            (bisect x19 (fun h19 =>
                              (bisect x15 (fun h15 =>
                                (d15.1 h15 h19)) (fun h15 =>
                                (bisect x22 (fun h22 =>
                                  (d15.2.2.1 h19 h22)) (fun h22 =>
                                  (bisect x23 (fun h23 =>
                                    (bisect x4 (fun h4 =>
                                      (d16.1 h4 h23)) (fun h4 =>
                                      (bisect x12 (fun h12 =>
                                        (d18.2.1 h12 h25)) (fun h12 =>
                                        (bisect x2 (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (c12 h2 h14 h17 h19 h23 h25)) (fun h14 =>
                                            (b10.2.2.2.2.1 h2 h14 h16)))) (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (b10.2.1 h2 h15 h14)) (fun h14 =>
                                            (bisect x0 (fun h0 =>
                                              (bisect x13 (fun h13 =>
                                                (bisect x3 (fun h3 =>
                                                  (bisect x11 (fun h11 =>
                                                    (c15 h3 h11 h17 h19 h23 h25)) (fun h11 =>
                                                    (b1.2.2.2.2.1 h3 h11 h12)))) (fun h3 =>
                                                  (bisect x10 (fun h10 =>
                                                    (bisect x8 (fun h8 =>
                                                      (z3 h0 h8 h10 h13)) (fun h8 =>
                                                      (b3.2.2.2.2.2.2.2 h8 h10 h13)))) (fun h10 =>
                                                    (d5.2.2.2 h3 h9 h10)))))) (fun h13 =>
                                                (d9.2.2.2 h7 h13 h14)))) (fun h0 =>
                                              (d0.2.2.2 h0 h1 h2)))))))))))) (fun h23 =>
                                    (b14.2.2.2.1 h22 h23 h25)))))))) (fun h19 =>
                              (d13.2.2.2 h19 h20 h21)))))) (fun h25 =>
                          (bisect x22 (fun h22 =>
                            (b14.2.2.2.2.1 h22 h18 h25)) (fun h22 =>
                            (bisect x23 (fun h23 =>
                              (b14.2.2.2.2.2.2.1 h23 h18 h25)) (fun h23 =>
                              (bisect x4 (fun h4 =>
                                (bisect x12 (fun h12 =>
                                  (bisect x21 (fun h21 =>
                                    (d18.1 h12 h21)) (fun h21 =>
                                    (bisect x19 (fun h19 =>
                                      (bisect x15 (fun h15 =>
                                        (d15.1 h15 h19)) (fun h15 =>
                                        (bisect x2 (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (c11 h2 h4 h12 h14)) (fun h14 =>
                                            (b10.2.2.2.2.1 h2 h14 h16)))) (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (b10.2.1 h2 h15 h14)) (fun h14 =>
                                            (bisect x0 (fun h0 =>
                                              (bisect x13 (fun h13 =>
                                                (bisect x3 (fun h3 =>
                                                  (bisect x11 (fun h11 =>
                                                    (z1 h3 h4 h11 h12)) (fun h11 =>
                                                    (b1.1 h3 h4 h11)))) (fun h3 =>
                                                  (bisect x10 (fun h10 =>
                                                    (bisect x8 (fun h8 =>
                                                      (z3 h0 h8 h10 h13)) (fun h8 =>
                                                      (b3.2.2.2.2.2.2.2 h8 h10 h13)))) (fun h10 =>
                                                    (d5.2.2.2 h3 h9 h10)))))) (fun h13 =>
                                                (d9.2.2.2 h7 h13 h14)))) (fun h0 =>
                                              (d0.2.2.2 h0 h1 h2)))))))))) (fun h19 =>
                                      (d13.2.2.2 h19 h20 h21)))))) (fun h12 =>
                                  (bisect x3 (fun h3 =>
                                    (b1.2.2.1 h3 h4 h12)) (fun h3 =>
                                    (bisect x11 (fun h11 =>
                                      (bisect x21 (fun h21 =>
                                        (bisect x19 (fun h19 =>
                                          (d13.2.1 h19 h21)) (fun h19 =>
                                          (bisect x15 (fun h15 =>
                                            (bisect x14 (fun h14 =>
                                              (bisect x2 (fun h2 =>
                                                (b10.2.2.1 h2 h15 h16)) (fun h2 =>
                                                (bisect x0 (fun h0 =>
                                                  (bisect x10 (fun h10 =>
                                                    (c1 h0 h5 h10 h11 h14)) (fun h10 =>
                                                    (d5.2.2.2 h3 h9 h10)))) (fun h0 =>
                                                  (d0.2.2.2 h0 h1 h2)))))) (fun h14 =>
                                              (b10.2.2.2.2.2.2.1 h15 h14 h16)))) (fun h15 =>
                                            (d15.2.2.2 h15 h19 h22)))))) (fun h21 =>
                                        (d18.2.2.2 h12 h21 h25)))) (fun h11 =>
                                      (b1.2.2.2.2.2.2.1 h4 h11 h12)))))))) (fun h4 =>
                                (d16.2.2.2 h4 h23 h24)))))))))))))))) (fun h17 =>
                  (bisect x24 (fun h24 =>
                    (bisect x4 (fun h4 =>
                      (d16.2.1 h4 h24)) (fun h4 =>
                      (bisect x23 (fun h23 =>
                        (d16.2.2.1 h23 h24)) (fun h23 =>
                        (bisect x22 (fun h22 =>
                          (bisect x19 (fun h19 =>
                            (d15.2.2.1 h19 h22)) (fun h19 =>
                            (bisect x21 (fun h21 =>
                              (bisect x12 (fun h12 =>
                                (d18.1 h12 h21)) (fun h12 =>
                                (bisect x25 (fun h25 =>
                                  (d18.2.2.1 h21 h25)) (fun h25 =>
                                  (bisect x18 (fun h18 =>
                                    (bisect x16 (fun h16 =>
                                      (d12.2.1 h16 h18)) (fun h16 =>
                                      (bisect x15 (fun h15 =>
                                        (d15.2.1 h15 h22)) (fun h15 =>
                                        (bisect x2 (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (c13 h2 h14 h18 h21 h22 h24)) (fun h14 =>
                                            (b10.2.2.2.2.1 h2 h14 h16)))) (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (b10.2.1 h2 h15 h14)) (fun h14 =>
                                            (bisect x0 (fun h0 =>
                                              (bisect x13 (fun h13 =>
                                                (bisect x3 (fun h3 =>
                                                  (bisect x11 (fun h11 =>
                                                    (c16 h3 h11 h18 h21 h22 h24)) (fun h11 =>
                                                    (b1.2.2.2.2.1 h3 h11 h12)))) (fun h3 =>
                                                  (bisect x10 (fun h10 =>
                                                    (bisect x8 (fun h8 =>
                                                      (z3 h0 h8 h10 h13)) (fun h8 =>
                                                      (b3.2.2.2.2.2.2.2 h8 h10 h13)))) (fun h10 =>
                                                    (d5.2.2.2 h3 h9 h10)))))) (fun h13 =>
                                                (d9.2.2.2 h7 h13 h14)))) (fun h0 =>
                                              (d0.2.2.2 h0 h1 h2)))))))))))) (fun h18 =>
                                    (b14.2.2.2.2.1 h22 h18 h25)))))))) (fun h21 =>
                              (d13.2.2.2 h19 h20 h21)))))) (fun h22 =>
                          (bisect x25 (fun h25 =>
                            (b14.2.2.2.1 h22 h23 h25)) (fun h25 =>
                            (bisect x18 (fun h18 =>
                              (b14.2.1 h22 h23 h18)) (fun h18 =>
                              (bisect x16 (fun h16 =>
                                (bisect x15 (fun h15 =>
                                  (bisect x19 (fun h19 =>
                                    (d15.1 h15 h19)) (fun h19 =>
                                    (bisect x21 (fun h21 =>
                                      (bisect x12 (fun h12 =>
                                        (d18.1 h12 h21)) (fun h12 =>
                                        (bisect x2 (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (z10 h2 h14 h15 h16)) (fun h14 =>
                                            (b10.1 h2 h15 h14)))) (fun h2 =>
                                          (bisect x14 (fun h14 =>
                                            (b10.2.2.2.2.2.1 h2 h14 h16)) (fun h14 =>
                                            (bisect x0 (fun h0 =>
                                              (bisect x13 (fun h13 =>
                                                (bisect x3 (fun h3 =>
                                                  (bisect x11 (fun h11 =>
                                                    (c14 h3 h11 h15 h16)) (fun h11 =>
                                                    (b1.2.2.2.2.1 h3 h11 h12)))) (fun h3 =>
                                                  (bisect x10 (fun h10 =>
                                                    (bisect x8 (fun h8 =>
                                                      (z3 h0 h8 h10 h13)) (fun h8 =>
                                                      (b3.2.2.2.2.2.2.2 h8 h10 h13)))) (fun h10 =>
                                                    (d5.2.2.2 h3 h9 h10)))))) (fun h13 =>
                                                (d9.2.2.2 h7 h13 h14)))) (fun h0 =>
                                              (d0.2.2.2 h0 h1 h2)))))))))) (fun h21 =>
                                      (d13.2.2.2 h19 h20 h21)))))) (fun h15 =>
                                  (bisect x2 (fun h2 =>
                                    (bisect x14 (fun h14 =>
                                      (b10.2.2.2.2.2.2.2 h15 h14 h16)) (fun h14 =>
                                      (bisect x19 (fun h19 =>
                                        (bisect x21 (fun h21 =>
                                          (d13.2.1 h19 h21)) (fun h21 =>
                                          (bisect x12 (fun h12 =>
                                            (bisect x3 (fun h3 =>
                                              (bisect x11 (fun h11 =>
                                                (b1.2.2.2.2.2.2.2 h4 h11 h12)) (fun h11 =>
                                                (bisect x8 (fun h8 =>
                                                  (bisect x13 (fun h13 =>
                                                    (c9 h2 h3 h5 h8 h13)) (fun h13 =>
                                                    (d9.2.2.2 h7 h13 h14)))) (fun h8 =>
                                                  (d7.2.2.2 h6 h8 h11)))))) (fun h3 =>
                                              (b1.2.2.2.1 h3 h4 h12)))) (fun h12 =>
                                            (d18.2.2.2 h12 h21 h25)))))) (fun h19 =>
                                        (d15.2.2.2 h15 h19 h22)))))) (fun h2 =>
                                    (b10.2.2.2.1 h2 h15 h16)))))) (fun h16 =>
                                (d12.2.2.2 h16 h17 h18)))))))))))))) (fun h24 =>
                    (d17.2.2.2 h17 h20 h24)))))))))))))))) (fun h5 =>
      (bisect x20 (fun h20 =>
        (bisect x17 (fun h17 =>
          (d17.1 h17 h20)) (fun h17 =>
          (bisect x21 (fun h21 =>
            (d13.2.2.1 h20 h21)) (fun h21 =>
            (bisect x19 (fun h19 =>
              (d13.1 h19 h20)) (fun h19 =>
              (bisect x24 (fun h24 =>
                (d17.2.2.1 h20 h24)) (fun h24 =>
                (bisect x1 (fun h1 =>
                  (bisect x9 (fun h9 =>
                    (d4.2.1 h1 h9)) (fun h9 =>
                    (bisect x2 (fun h2 =>
                      (d0.2.2.1 h1 h2)) (fun h2 =>
                      (bisect x0 (fun h0 =>
                        (d0.1 h0 h1)) (fun h0 =>
                        (bisect x8 (fun h8 =>
                          (bisect x6 (fun h6 =>
                            (d7.1 h6 h8)) (fun h6 =>
                            (bisect x7 (fun h7 =>
                              (bisect x14 (fun h14 =>
                                (d9.2.1 h7 h14)) (fun h14 =>
                                (bisect x13 (fun h13 =>
                                  (d9.1 h7 h13)) (fun h13 =>
                                  (bisect x10 (fun h10 =>
                                    (bisect x3 (fun h3 =>
                                      (d5.2.1 h3 h10)) (fun h3 =>
                                      (bisect x11 (fun h11 =>
                                        (d7.2.2.1 h8 h11)) (fun h11 =>
                                        (bisect x16 (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (c6 h1 h7 h8 h10 h15 h16)) (fun h15 =>
                                            (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x22 (fun h22 =>
                                                (bisect x4 (fun h4 =>
                                                  (bisect x12 (fun h12 =>
                                                    (c5 h1 h4 h7 h8 h10 h12)) (fun h12 =>
                                                    (b1.2.2.2.2.2.2.1 h4 h11 h12)))) (fun h4 =>
                                                  (bisect x23 (fun h23 =>
                                                    (bisect x25 (fun h25 =>
                                                      (z14 h18 h22 h23 h25)) (fun h25 =>
                                                      (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))))) (fun h22 =>
                                                (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))))))))))) (fun h10 =>
                                    (b3.2.2.2.2.2.2.1 h8 h10 h13)))))))) (fun h7 =>
                              (d2.2.2.2 h5 h6 h7)))))) (fun h8 =>
                          (bisect x13 (fun h13 =>
                            (b3.2.2.2.1 h0 h8 h13)) (fun h13 =>
                            (bisect x10 (fun h10 =>
                              (b3.2.1 h0 h8 h10)) (fun h10 =>
                              (bisect x3 (fun h3 =>
                                (bisect x11 (fun h11 =>
                                  (bisect x6 (fun h6 =>
                                    (d7.2.1 h6 h11)) (fun h6 =>
                                    (bisect x7 (fun h7 =>
                                      (bisect x14 (fun h14 =>
                                        (d9.2.1 h7 h14)) (fun h14 =>
                                        (bisect x16 (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (c14 h3 h11 h15 h16)) (fun h15 =>
                                            (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x22 (fun h22 =>
                                                (bisect x4 (fun h4 =>
                                                  (bisect x12 (fun h12 =>
                                                    (z1 h3 h4 h11 h12)) (fun h12 =>
                                                    (b1.2.2.1 h3 h4 h12)))) (fun h4 =>
                                                  (bisect x23 (fun h23 =>
                                                    (bisect x25 (fun h25 =>
                                                      (z14 h18 h22 h23 h25)) (fun h25 =>
                                                      (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))))) (fun h22 =>
                                                (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))))))))) (fun h7 =>
                                      (d2.2.2.2 h5 h6 h7)))))) (fun h11 =>
                                  (bisect x4 (fun h4 =>
                                    (b1.1 h3 h4 h11)) (fun h4 =>
                                    (bisect x12 (fun h12 =>
                                      (bisect x6 (fun h6 =>
                                        (bisect x7 (fun h7 =>
                                          (d2.2.2.1 h6 h7)) (fun h7 =>
                                          (bisect x14 (fun h14 =>
                                            (bisect x15 (fun h15 =>
                                              (bisect x16 (fun h16 =>
                                                (b10.2.2.2.2.2.1 h2 h14 h16)) (fun h16 =>
                                                (bisect x18 (fun h18 =>
                                                  (bisect x23 (fun h23 =>
                                                    (c18 h12 h15 h18 h20 h23)) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))) (fun h18 =>
                                                  (d12.2.2.2 h16 h17 h18)))))) (fun h15 =>
                                              (b10.2.1 h2 h15 h14)))) (fun h14 =>
                                            (d9.2.2.2 h7 h13 h14)))))) (fun h6 =>
                                        (d7.2.2.2 h6 h8 h11)))) (fun h12 =>
                                      (b1.2.2.2.2.1 h3 h11 h12)))))))) (fun h3 =>
                                (d5.2.2.2 h3 h9 h10)))))))))))))))) (fun h1 =>
                  (bisect x9 (fun h9 =>
                    (bisect x3 (fun h3 =>
                      (d5.1 h3 h9)) (fun h3 =>
                      (bisect x10 (fun h10 =>
                        (d5.2.2.1 h9 h10)) (fun h10 =>
                        (bisect x13 (fun h13 =>
                          (bisect x7 (fun h7 =>
                            (d9.1 h7 h13)) (fun h7 =>
                            (bisect x6 (fun h6 =>
                              (bisect x11 (fun h11 =>
                                (d7.2.1 h6 h11)) (fun h11 =>
                                (bisect x8 (fun h8 =>
                                  (d7.1 h6 h8)) (fun h8 =>
                                  (bisect x0 (fun h0 =>
                                    (bisect x2 (fun h2 =>
                                      (d0.2.1 h0 h2)) (fun h2 =>
                                      (bisect x14 (fun h14 =>
                                        (d9.2.2.1 h13 h14)) (fun h14 =>
                                        (bisect x16 (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (c2 h0 h6 h9 h13 h15 h16)) (fun h15 =>
                                            (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x22 (fun h22 =>
                                                (bisect x4 (fun h4 =>
                                                  (bisect x12 (fun h12 =>
                                                    (c0 h0 h4 h6 h9 h12 h13)) (fun h12 =>
                                                    (b1.2.2.2.2.2.2.1 h4 h11 h12)))) (fun h4 =>
                                                  (bisect x23 (fun h23 =>
                                                    (bisect x25 (fun h25 =>
                                                      (z14 h18 h22 h23 h25)) (fun h25 =>
                                                      (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))))) (fun h22 =>
                                                (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))))))))))) (fun h0 =>
                                    (b3.2.2.2.1 h0 h8 h13)))))))) (fun h6 =>
                              (d2.2.2.2 h5 h6 h7)))))) (fun h13 =>
                          (bisect x8 (fun h8 =>
                            (b3.2.2.2.2.2.2.1 h8 h10 h13)) (fun h8 =>
                            (bisect x0 (fun h0 =>
                              (b3.2.2.2.2.1 h0 h10 h13)) (fun h0 =>
                              (bisect x2 (fun h2 =>
                                (bisect x14 (fun h14 =>
                                  (bisect x7 (fun h7 =>
                                    (d9.2.1 h7 h14)) (fun h7 =>
                                    (bisect x6 (fun h6 =>
                                      (bisect x11 (fun h11 =>
                                        (d7.2.1 h6 h11)) (fun h11 =>
                                        (bisect x16 (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (z10 h2 h14 h15 h16)) (fun h15 =>
                                            (b10.2.2.2.2.2.2.2 h15 h14 h16)))) (fun h16 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.1 h2 h15 h16)) (fun h15 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x22 (fun h22 =>
                                                (bisect x4 (fun h4 =>
                                                  (bisect x12 (fun h12 =>
                                                    (c11 h2 h4 h12 h14)) (fun h12 =>
                                                    (b1.2.2.2.2.2.2.1 h4 h11 h12)))) (fun h4 =>
                                                  (bisect x23 (fun h23 =>
                                                    (bisect x25 (fun h25 =>
                                                      (z14 h18 h22 h23 h25)) (fun h25 =>
                                                      (b14.2.2.1 h22 h23 h25)))) (fun h23 =>
                                                    (d16.2.2.2 h4 h23 h24)))))) (fun h22 =>
                                                (d15.2.2.2 h15 h19 h22)))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))))))))) (fun h6 =>
                                      (d2.2.2.2 h5 h6 h7)))))) (fun h14 =>
                                  (bisect x16 (fun h16 =>
                                    (bisect x15 (fun h15 =>
                                      (b10.1 h2 h15 h14)) (fun h15 =>
                                      (bisect x7 (fun h7 =>
                                        (bisect x6 (fun h6 =>
                                          (d2.2.2.1 h6 h7)) (fun h6 =>
                                          (bisect x11 (fun h11 =>
                                            (bisect x4 (fun h4 =>
                                              (bisect x12 (fun h12 =>
                                                (b1.2.2.2.2.2.1 h3 h11 h12)) (fun h12 =>
                                                (bisect x22 (fun h22 =>
                                                  (bisect x25 (fun h25 =>
                                                    (c17 h4 h16 h20 h22 h25)) (fun h25 =>
                                                    (d18.2.2.2 h12 h21 h25)))) (fun h22 =>
                                                  (d15.2.2.2 h15 h19 h22)))))) (fun h4 =>
                                              (b1.2.1 h3 h4 h11)))) (fun h11 =>
                                            (d7.2.2.2 h6 h8 h11)))))) (fun h7 =>
                                        (d9.2.2.2 h7 h13 h14)))))) (fun h16 =>
                                    (b10.2.2.2.2.1 h2 h14 h16)))))) (fun h2 =>
                                (d0.2.2.2 h0 h1 h2)))))))))))))) (fun h9 =>
                    (d4.2.2.2 h1 h5 h9)))))))))))))) (fun h20 =>
        (bisect x1 (fun h1 =>
          (bisect x9 (fun h9 =>
            (d4.2.1 h1 h9)) (fun h9 =>
            (bisect x2 (fun h2 =>
              (d0.2.2.1 h1 h2)) (fun h2 =>
              (bisect x0 (fun h0 =>
                (d0.1 h0 h1)) (fun h0 =>
                (bisect x16 (fun h16 =>
                  (bisect x15 (fun h15 =>
                    (bisect x17 (fun h17 =>
                      (d12.1 h16 h17)) (fun h17 =>
                      (bisect x19 (fun h19 =>
                        (d15.1 h15 h19)) (fun h19 =>
                        (bisect x21 (fun h21 =>
                          (bisect x24 (fun h24 =>
                            (bisect x14 (fun h14 =>
                              (b10.2.2.2.2.2.1 h2 h14 h16)) (fun h14 =>
                              (bisect x4 (fun h4 =>
                                (d16.2.1 h4 h24)) (fun h4 =>
                                (bisect x12 (fun h12 =>
                                  (d18.1 h12 h21)) (fun h12 =>
                                  (bisect x18 (fun h18 =>
                                    (d12.2.1 h16 h18)) (fun h18 =>
                                    (bisect x22 (fun h22 =>
                                      (d15.2.1 h15 h22)) (fun h22 =>
                                      (bisect x23 (fun h23 =>
                                        (d16.2.2.1 h23 h24)) (fun h23 =>
                                        (bisect x25 (fun h25 =>
                                          (d18.2.2.1 h21 h25)) (fun h25 =>
                                          (bisect x11 (fun h11 =>
                                            (bisect x3 (fun h3 =>
                                              (c14 h3 h11 h15 h16)) (fun h3 =>
                                              (b1.2.1 h3 h4 h11)))) (fun h11 =>
                                            (bisect x3 (fun h3 =>
                                              (b1.2.2.2.2.1 h3 h11 h12)) (fun h3 =>
                                              (bisect x10 (fun h10 =>
                                                (bisect x8 (fun h8 =>
                                                  (bisect x7 (fun h7 =>
                                                    (c6 h1 h7 h8 h10 h15 h16)) (fun h7 =>
                                                    (bisect x6 (fun h6 =>
                                                      (d7.1 h6 h8)) (fun h6 =>
                                                      (d2.2.2.2 h5 h6 h7)))))) (fun h8 =>
                                                  (b3.2.1 h0 h8 h10)))) (fun h10 =>
                                                (d5.2.2.2 h3 h9 h10)))))))))))))))))))))) (fun h24 =>
                            (d17.2.2.2 h17 h20 h24)))) (fun h21 =>
                          (d13.2.2.2 h19 h20 h21)))))))) (fun h15 =>
                    (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                  (bisect x8 (fun h8 =>
                    (bisect x6 (fun h6 =>
                      (d7.1 h6 h8)) (fun h6 =>
                      (bisect x7 (fun h7 =>
                        (bisect x13 (fun h13 =>
                          (d9.1 h7 h13)) (fun h13 =>
                          (bisect x10 (fun h10 =>
                            (bisect x14 (fun h14 =>
                              (d9.2.1 h7 h14)) (fun h14 =>
                              (bisect x15 (fun h15 =>
                                (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                (bisect x3 (fun h3 =>
                                  (d5.2.1 h3 h10)) (fun h3 =>
                                  (bisect x11 (fun h11 =>
                                    (d7.2.2.1 h8 h11)) (fun h11 =>
                                    (bisect x4 (fun h4 =>
                                      (bisect x12 (fun h12 =>
                                        (c5 h1 h4 h7 h8 h10 h12)) (fun h12 =>
                                        (b1.2.2.2.2.2.2.1 h4 h11 h12)))) (fun h4 =>
                                      (bisect x12 (fun h12 =>
                                        (b1.2.2.2.1 h3 h4 h12)) (fun h12 =>
                                        (bisect x17 (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (d17.2.1 h17 h24)) (fun h24 =>
                                            (bisect x23 (fun h23 =>
                                              (bisect x18 (fun h18 =>
                                                (d12.2.2.1 h17 h18)) (fun h18 =>
                                                (bisect x25 (fun h25 =>
                                                  (bisect x19 (fun h19 =>
                                                    (c7 h1 h7 h8 h10 h17 h19 h23 h25)) (fun h19 =>
                                                    (bisect x21 (fun h21 =>
                                                      (d18.2.2.1 h21 h25)) (fun h21 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h25 =>
                                                  (b14.2.2.2.2.2.2.1 h23 h18 h25)))))) (fun h23 =>
                                              (d16.2.2.2 h4 h23 h24)))))) (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x23 (fun h23 =>
                                                (d16.2.2.1 h23 h24)) (fun h23 =>
                                                (bisect x22 (fun h22 =>
                                                  (bisect x21 (fun h21 =>
                                                    (c8 h1 h7 h8 h10 h18 h21 h22 h24)) (fun h21 =>
                                                    (bisect x19 (fun h19 =>
                                                      (d15.2.2.1 h19 h22)) (fun h19 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h22 =>
                                                  (b14.2.1 h22 h23 h18)))))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))) (fun h24 =>
                                            (d17.2.2.2 h17 h20 h24)))))))))))))))))) (fun h10 =>
                            (b3.2.2.2.2.2.2.1 h8 h10 h13)))))) (fun h7 =>
                        (d2.2.2.2 h5 h6 h7)))))) (fun h8 =>
                    (bisect x13 (fun h13 =>
                      (b3.2.2.2.1 h0 h8 h13)) (fun h13 =>
                      (bisect x10 (fun h10 =>
                        (b3.2.1 h0 h8 h10)) (fun h10 =>
                        (bisect x3 (fun h3 =>
                          (bisect x4 (fun h4 =>
                            (bisect x12 (fun h12 =>
                              (bisect x11 (fun h11 =>
                                (z1 h3 h4 h11 h12)) (fun h11 =>
                                (b1.1 h3 h4 h11)))) (fun h12 =>
                              (b1.2.2.1 h3 h4 h12)))) (fun h4 =>
                            (bisect x19 (fun h19 =>
                              (bisect x15 (fun h15 =>
                                (d15.1 h15 h19)) (fun h15 =>
                                (bisect x21 (fun h21 =>
                                  (d13.2.1 h19 h21)) (fun h21 =>
                                  (bisect x14 (fun h14 =>
                                    (b10.2.1 h2 h15 h14)) (fun h14 =>
                                    (bisect x7 (fun h7 =>
                                      (bisect x6 (fun h6 =>
                                        (d2.2.2.1 h6 h7)) (fun h6 =>
                                        (bisect x11 (fun h11 =>
                                          (bisect x12 (fun h12 =>
                                            (b1.2.2.2.2.2.2.2 h4 h11 h12)) (fun h12 =>
                                            (bisect x25 (fun h25 =>
                                              (bisect x22 (fun h22 =>
                                                (d15.2.2.1 h19 h22)) (fun h22 =>
                                                (bisect x23 (fun h23 =>
                                                  (bisect x17 (fun h17 =>
                                                    (c15 h3 h11 h17 h19 h23 h25)) (fun h17 =>
                                                    (bisect x18 (fun h18 =>
                                                      (b14.2.2.2.2.2.1 h22 h18 h25)) (fun h18 =>
                                                      (d12.2.2.2 h16 h17 h18)))))) (fun h23 =>
                                                  (b14.2.2.2.1 h22 h23 h25)))))) (fun h25 =>
                                              (d18.2.2.2 h12 h21 h25)))))) (fun h11 =>
                                          (d7.2.2.2 h6 h8 h11)))))) (fun h7 =>
                                      (d9.2.2.2 h7 h13 h14)))))))))) (fun h19 =>
                              (bisect x21 (fun h21 =>
                                (bisect x12 (fun h12 =>
                                  (d18.1 h12 h21)) (fun h12 =>
                                  (bisect x11 (fun h11 =>
                                    (bisect x6 (fun h6 =>
                                      (d7.2.1 h6 h11)) (fun h6 =>
                                      (bisect x7 (fun h7 =>
                                        (bisect x14 (fun h14 =>
                                          (d9.2.1 h7 h14)) (fun h14 =>
                                          (bisect x15 (fun h15 =>
                                            (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                            (bisect x22 (fun h22 =>
                                              (bisect x25 (fun h25 =>
                                                (d18.2.2.1 h21 h25)) (fun h25 =>
                                                (bisect x18 (fun h18 =>
                                                  (bisect x24 (fun h24 =>
                                                    (c16 h3 h11 h18 h21 h22 h24)) (fun h24 =>
                                                    (bisect x17 (fun h17 =>
                                                      (d12.2.2.1 h17 h18)) (fun h17 =>
                                                      (d17.2.2.2 h17 h20 h24)))))) (fun h18 =>
                                                  (b14.2.2.2.2.1 h22 h18 h25)))))) (fun h22 =>
                                              (d15.2.2.2 h15 h19 h22)))))))) (fun h7 =>
                                        (d2.2.2.2 h5 h6 h7)))))) (fun h11 =>
                                    (b1.2.2.2.2.1 h3 h11 h12)))))) (fun h21 =>
                                (d13.2.2.2 h19 h20 h21)))))))) (fun h3 =>
                          (d5.2.2.2 h3 h9 h10)))))))))))))))))) (fun h1 =>
          (bisect x9 (fun h9 =>
            (bisect x3 (fun h3 =>
              (d5.1 h3 h9)) (fun h3 =>
              (bisect x10 (fun h10 =>
                (d5.2.2.1 h9 h10)) (fun h10 =>
                (bisect x4 (fun h4 =>
                  (bisect x24 (fun h24 =>
                    (d16.2.1 h4 h24)) (fun h24 =>
                    (bisect x17 (fun h17 =>
                      (bisect x16 (fun h16 =>
                        (d12.1 h16 h17)) (fun h16 =>
                        (bisect x23 (fun h23 =>
                          (d16.1 h4 h23)) (fun h23 =>
                          (bisect x18 (fun h18 =>
                            (d12.2.2.1 h17 h18)) (fun h18 =>
                            (bisect x14 (fun h14 =>
                              (bisect x13 (fun h13 =>
                                (d9.2.2.1 h13 h14)) (fun h13 =>
                                (bisect x8 (fun h8 =>
                                  (b3.2.2.2.2.2.2.1 h8 h10 h13)) (fun h8 =>
                                  (bisect x0 (fun h0 =>
                                    (b3.2.2.2.2.1 h0 h10 h13)) (fun h0 =>
                                    (bisect x2 (fun h2 =>
                                      (bisect x12 (fun h12 =>
                                        (c11 h2 h4 h12 h14)) (fun h12 =>
                                        (bisect x15 (fun h15 =>
                                          (b10.2.2.1 h2 h15 h16)) (fun h15 =>
                                          (bisect x7 (fun h7 =>
                                            (d9.2.1 h7 h14)) (fun h7 =>
                                            (bisect x6 (fun h6 =>
                                              (bisect x11 (fun h11 =>
                                                (d7.2.1 h6 h11)) (fun h11 =>
                                                (b1.2.2.2.2.2.2.1 h4 h11 h12)))) (fun h6 =>
                                              (d2.2.2.2 h5 h6 h7)))))))))) (fun h2 =>
                                      (d0.2.2.2 h0 h1 h2)))))))))) (fun h14 =>
                              (bisect x15 (fun h15 =>
                                (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                (bisect x2 (fun h2 =>
                                  (b10.2.2.2.2.1 h2 h14 h16)) (fun h2 =>
                                  (bisect x0 (fun h0 =>
                                    (bisect x8 (fun h8 =>
                                      (b3.1 h0 h8 h10)) (fun h8 =>
                                      (bisect x13 (fun h13 =>
                                        (bisect x7 (fun h7 =>
                                          (d9.1 h7 h13)) (fun h7 =>
                                          (bisect x6 (fun h6 =>
                                            (bisect x12 (fun h12 =>
                                              (c0 h0 h4 h6 h9 h12 h13)) (fun h12 =>
                                              (bisect x11 (fun h11 =>
                                                (d7.2.1 h6 h11)) (fun h11 =>
                                                (b1.2.2.2.2.2.2.1 h4 h11 h12)))))) (fun h6 =>
                                            (d2.2.2.2 h5 h6 h7)))))) (fun h13 =>
                                        (b3.2.2.2.2.1 h0 h10 h13)))))) (fun h0 =>
                                    (d0.2.2.2 h0 h1 h2)))))))))))))))) (fun h17 =>
                      (d17.2.2.2 h17 h20 h24)))))) (fun h4 =>
                  (bisect x11 (fun h11 =>
                    (b1.2.1 h3 h4 h11)) (fun h11 =>
                    (bisect x12 (fun h12 =>
                      (b1.2.2.2.1 h3 h4 h12)) (fun h12 =>
                      (bisect x13 (fun h13 =>
                        (bisect x7 (fun h7 =>
                          (d9.1 h7 h13)) (fun h7 =>
                          (bisect x6 (fun h6 =>
                            (bisect x8 (fun h8 =>
                              (d7.1 h6 h8)) (fun h8 =>
                              (bisect x0 (fun h0 =>
                                (bisect x2 (fun h2 =>
                                  (d0.2.1 h0 h2)) (fun h2 =>
                                  (bisect x14 (fun h14 =>
                                    (d9.2.2.1 h13 h14)) (fun h14 =>
                                    (bisect x16 (fun h16 =>
                                      (bisect x15 (fun h15 =>
                                        (c2 h0 h6 h9 h13 h15 h16)) (fun h15 =>
                                        (b10.2.2.2.1 h2 h15 h16)))) (fun h16 =>
                                      (bisect x15 (fun h15 =>
                                        (b10.2.2.2.2.2.2.1 h15 h14 h16)) (fun h15 =>
                                        (bisect x17 (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (d17.2.1 h17 h24)) (fun h24 =>
                                            (bisect x23 (fun h23 =>
                                              (bisect x18 (fun h18 =>
                                                (d12.2.2.1 h17 h18)) (fun h18 =>
                                                (bisect x25 (fun h25 =>
                                                  (bisect x19 (fun h19 =>
                                                    (c3 h0 h6 h9 h13 h17 h19 h23 h25)) (fun h19 =>
                                                    (bisect x21 (fun h21 =>
                                                      (d18.2.2.1 h21 h25)) (fun h21 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h25 =>
                                                  (b14.2.2.2.2.2.2.1 h23 h18 h25)))))) (fun h23 =>
                                              (d16.2.2.2 h4 h23 h24)))))) (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x23 (fun h23 =>
                                                (d16.2.2.1 h23 h24)) (fun h23 =>
                                                (bisect x22 (fun h22 =>
                                                  (bisect x21 (fun h21 =>
                                                    (c4 h0 h6 h9 h13 h18 h21 h22 h24)) (fun h21 =>
                                                    (bisect x19 (fun h19 =>
                                                      (d15.2.2.1 h19 h22)) (fun h19 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h22 =>
                                                  (b14.2.1 h22 h23 h18)))))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))) (fun h24 =>
                                            (d17.2.2.2 h17 h20 h24)))))))))))))) (fun h0 =>
                                (b3.2.2.2.1 h0 h8 h13)))))) (fun h6 =>
                            (d2.2.2.2 h5 h6 h7)))))) (fun h13 =>
                        (bisect x0 (fun h0 =>
                          (b3.2.2.2.2.1 h0 h10 h13)) (fun h0 =>
                          (bisect x8 (fun h8 =>
                            (b3.2.2.2.2.2.2.1 h8 h10 h13)) (fun h8 =>
                            (bisect x6 (fun h6 =>
                              (bisect x7 (fun h7 =>
                                (d2.2.2.1 h6 h7)) (fun h7 =>
                                (bisect x2 (fun h2 =>
                                  (bisect x14 (fun h14 =>
                                    (bisect x16 (fun h16 =>
                                      (bisect x15 (fun h15 =>
                                        (z10 h2 h14 h15 h16)) (fun h15 =>
                                        (b10.2.2.2.2.2.2.2 h15 h14 h16)))) (fun h16 =>
                                      (bisect x15 (fun h15 =>
                                        (b10.2.2.1 h2 h15 h16)) (fun h15 =>
                                        (bisect x17 (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (d17.2.1 h17 h24)) (fun h24 =>
                                            (bisect x23 (fun h23 =>
                                              (bisect x18 (fun h18 =>
                                                (d12.2.2.1 h17 h18)) (fun h18 =>
                                                (bisect x25 (fun h25 =>
                                                  (bisect x19 (fun h19 =>
                                                    (c12 h2 h14 h17 h19 h23 h25)) (fun h19 =>
                                                    (bisect x21 (fun h21 =>
                                                      (d18.2.2.1 h21 h25)) (fun h21 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h25 =>
                                                  (b14.2.2.2.2.2.2.1 h23 h18 h25)))))) (fun h23 =>
                                              (d16.2.2.2 h4 h23 h24)))))) (fun h17 =>
                                          (bisect x24 (fun h24 =>
                                            (bisect x18 (fun h18 =>
                                              (bisect x23 (fun h23 =>
                                                (d16.2.2.1 h23 h24)) (fun h23 =>
                                                (bisect x22 (fun h22 =>
                                                  (bisect x21 (fun h21 =>
                                                    (c13 h2 h14 h18 h21 h22 h24)) (fun h21 =>
                                                    (bisect x19 (fun h19 =>
                                                      (d15.2.2.1 h19 h22)) (fun h19 =>
                                                      (d13.2.2.2 h19 h20 h21)))))) (fun h22 =>
                                                  (b14.2.1 h22 h23 h18)))))) (fun h18 =>
                                              (d12.2.2.2 h16 h17 h18)))) (fun h24 =>
                                            (d17.2.2.2 h17 h20 h24)))))))))) (fun h14 =>
                                    (d9.2.2.2 h7 h13 h14)))) (fun h2 =>
                                  (d0.2.2.2 h0 h1 h2)))))) (fun h6 =>
                              (d7.2.2.2 h6 h8 h11)))))))))))))))))))) (fun h9 =>
            (d4.2.2.2 h1 h5 h9)))))))))

theorem obstruction20 {V : Type} (vs : List V) (lab : V → Nat)
    (C : List (V × V)) (I : List Pair) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Bool) :
    ¬ Realizes 20 pairs20 (outside20 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25) vs lab C I := by
  intro h
  exact impossible x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (project h (by decide))

#print axioms obstruction20
end Bag
