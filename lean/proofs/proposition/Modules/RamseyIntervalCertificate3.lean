import RamseyIntervalCore

private def ramseyMidpoint11Paths0 : List (RamseyCell 22) := [
  ⟨(3043/4800), [(8,1), (7,1), (6,1), (16,4), (13,3), (9,2)]⟩,
  ⟨(7087/6400), [(8,1), (14,3), (7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(7087/4800), [(7,1), (6,1), (5,1), (9,2), (3,1), (2,1)]⟩,
  ⟨(28779/13600), [(7,1), (13,3), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11131/4800), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(15963/5600), [(6,1), (12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(2699/800), [(9,2), (16,5), (21,8), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(19219/4800), [(5,1), (11,3), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(25399/5600), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(7927/1600), [(8,2), (4,1), (7,2), (14,5), (19,8), (2,1), (1,1)]⟩,
  ⟨(49113/8800), [(4,1), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(371/64), [(7,2), (3,1), (9,3), (2,1), (21,10), (1,1)]⟩
]
private theorem ramseyMidpoint11Paths0_checked :
    ramseyCellCheck 33 (337/800) (563/80) (371/64) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Paths0 = true := by decide +kernel

private def ramseyMidpoint11Paths1 : List (RamseyCell 22) := [
  ⟨(56527/8800), [(7,2), (17,7), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(10623/1600), [(4,1), (9,3), (6,2), (2,1), (8,3), (1,1), (20,10)]⟩,
  ⟨(63941/8800), [(9,3), (11,4), (6,2), (16,7), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(6349/800), [(16,7), (6,2), (14,6), (17,8), (21,11), (15,7), (7,3), (4,2)]⟩,
  ⟨(14271/1760), [(14,6), (10,4), (5,2), (7,3), (4,2)]⟩,
  ⟨(7023/800), [(6,2), (10,4), (15,7), (5,2), (13,6), (16,8), (20,11), (14,7), (17,9)]⟩,
  ⟨(78769/8800), [(15,7), (19,10), (13,6), (9,4), (4,2), (6,3)]⟩,
  ⟨(7697/800), [(3,1), (19,10), (13,6), (5,2), (9,4), (14,7), (4,2), (6,3)]⟩,
  ⟨(56517/5600), [(13,6), (21,12), (5,2), (14,7), (18,10), (12,6), (19,11), (20,12), (3,2)]⟩,
  ⟨(75223/7200), [(5,2), (18,10), (12,6), (10,5), (13,7), (3,2)]⟩,
  ⟨(8653/800), [(18,10), (19,11), (20,12), (4,2), (13,7), (17,10), (3,2)]⟩,
  ⟨(73087/6400), [(15,8), (20,12), (21,13), (10,5), (6,3), (1,1), (11,6), (3,2)]⟩
]
private theorem ramseyMidpoint11Paths1_checked :
    ramseyCellCheck 33 (337/800) (563/80) (73087/6400) (⟨0, by decide⟩ : Fin 22) (371/64)
      ramseyMidpoint11Paths1 = true := by decide +kernel

private def ramseyMidpoint11Paths2 : List (RamseyCell 22) := [
  ⟨(17471/1440), [(16,9), (10,5), (17,10), (18,11), (19,12), (15,9), (7,4)]⟩,
  ⟨(10001/800), [(17,10), (18,11), (2,1), (11,6), (15,9), (12,7), (5,3)]⟩,
  ⟨(31351/2400), [(14,8), (20,13), (15,9), (9,5), (16,10), (17,11), (18,12), (19,13)]⟩,
  ⟨(2191/160), [(15,9), (16,10), (17,11), (7,4), (10,6), (14,9), (8,5)]⟩,
  ⟨(33373/2400), [(12,7), (18,12), (19,13), (14,9), (8,5)]⟩,
  ⟨(11629/800), [(9,5), (19,13), (21,15), (14,9), (15,10), (16,11), (6,4)]⟩,
  ⟨(7079/480), [(13,8), (7,4), (5,3), (11,7), (17,12), (12,8)]⟩,
  ⟨(12303/800), [(2,1), (14,9), (15,10), (5,3), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(37417/2400), [(10,6), (16,11), (17,12), (12,8), (6,4), (4,3)]⟩,
  ⟨(12977/800), [(7,4), (11,7), (5,3), (12,8), (13,9), (14,10), (4,3)]⟩,
  ⟨(39439/2400), [(11,7), (5,3), (3,2), (9,6), (15,11), (4,3)]⟩,
  ⟨(41233/2400), [(12,8), (13,9), (14,10), (15,11), (10,7), (4,3), (2,2)]⟩
]
private theorem ramseyMidpoint11Paths2_checked :
    ramseyCellCheck 33 (337/800) (563/80) (41233/2400) (⟨0, by decide⟩ : Fin 22) (73087/6400)
      ramseyMidpoint11Paths2 = true := by decide +kernel

private def ramseyMidpoint11Paths3 : List (RamseyCell 22) := [
  ⟨(25391/1440), [(14,10), (16,12), (10,7), (11,8), (12,9), (2,2)]⟩,
  ⟨(43483/2400), [(9,6), (3,2), (10,7), (11,8), (12,9), (13,10), (8,6)]⟩,
  ⟨(133021/7200), [(9,6), (10,7), (11,8), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(9101/480), [(10,7), (11,8), (12,9), (13,10), (8,6), (2,2)]⟩,
  ⟨(47299/2400), [(3,2), (7,5), (1,1), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(212677/10400), [(7,5), (8,6), (9,7), (5,4), (2,2), (6,5)]⟩,
  ⟨(49549/2400), [(3,2), (8,6), (4,3), (20,18), (11,9), (6,5)]⟩,
  ⟨(56961/2720), [(8,6), (4,3), (10,8), (12,10), (6,5), (7,6)]⟩,
  ⟨(102463/4800), [(8,6), (9,7), (10,8), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(296263/13600), [(9,7), (11,9), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(53029/2400), [(17,15), (12,10), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(143919/6400), [(4,3), (21,20), (5,4), (6,5), (7,6), (8,7), (9,8)]⟩
]
private theorem ramseyMidpoint11Paths3_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) (41233/2400)
      ramseyMidpoint11Paths3 = true := by decide +kernel

private def ramseyMidpoint11Paths4 : List (RamseyCell 22) := [
  ⟨(55051/2400), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(149311/6400), [(5,4), (6,5), (7,6), (8,7), (13,12), (20,20), (4,4)]⟩,
  ⟨(57073/2400), [(5,4), (17,16), (16,15), (15,14), (10,9), (3,3), (4,4)]⟩,
  ⟨(154703/6400), [(5,4), (6,5), (7,6), (12,11), (19,19), (3,3), (4,4)]⟩,
  ⟨(11819/480), [(15,14), (14,13), (9,8), (2,2), (3,3), (4,4)]⟩,
  ⟨(32019/1280), [(6,5), (11,10), (18,18), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(345579/13600), [(8,7), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(165487/6400), [(8,7), (17,17), (1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(357037/13600), [(16,16), (15,15), (14,14), (13,13), (12,12), (7,7)]⟩,
  ⟨(170879/6400), [(1,1), (2,2), (3,3), (4,4), (9,9), (16,17)]⟩,
  ⟨(21583/800), [(14,14), (18,19), (12,12), (10,10), (16,17), (15,16)]⟩,
  ⟨(375463/13600), [(1,1), (2,2), (4,4), (7,7), (15,16), (14,15), (18,20)]⟩
]
private theorem ramseyMidpoint11Paths4_checked :
    ramseyCellCheck 33 (337/800) (563/80) (375463/13600) (⟨0, by decide⟩ : Fin 22) (143919/6400)
      ramseyMidpoint11Paths4 = true := by decide +kernel

private def ramseyMidpoint11Paths5 : List (RamseyCell 22) := [
  ⟨(22257/800), [(17,18), (11,11), (3,3), (15,16), (14,15), (13,14)]⟩,
  ⟨(22807/800), [(1,1), (3,3), (6,6), (14,15), (13,14), (12,13)]⟩,
  ⟨(255253/8800), [(9,9), (14,15), (20,23), (13,14), (12,13), (11,12)]⟩,
  ⟨(4721/160), [(14,15), (20,23), (13,14), (12,13), (11,12), (15,17), (9,10)]⟩,
  ⟨(24099/800), [(7,7), (4,4), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(24279/800), [(12,13), (11,12), (10,11), (14,16), (8,9)]⟩,
  ⟨(24773/800), [(3,3), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(24953/800), [(11,12), (10,11), (9,10), (16,19), (12,14)]⟩,
  ⟨(25503/800), [(2,2), (10,11), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(491961/15200), [(10,11), (16,19), (9,10), (8,9), (7,8), (6,7), (11,13), (4,5)]⟩,
  ⟨(26291/800), [(9,10), (8,9), (7,8), (11,13), (5,6), (4,5)]⟩,
  ⟨33, [(15,18), (17,21), (14,17), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint11Paths5_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (375463/13600)
      ramseyMidpoint11Paths5 = true := by decide +kernel

private def ramseyMidpoint11Join0 := ramseyMidpoint11Paths0 ++ ramseyMidpoint11Paths1
private theorem ramseyMidpoint11Join0_checked :
    ramseyCellCheck 33 (337/800) (563/80) (73087/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join0 = true := ramseyCellCheck_append ramseyMidpoint11Paths0_checked ramseyMidpoint11Paths1_checked

private def ramseyMidpoint11Join1 := ramseyMidpoint11Paths2 ++ ramseyMidpoint11Paths3
private theorem ramseyMidpoint11Join1_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) (73087/6400)
      ramseyMidpoint11Join1 = true := ramseyCellCheck_append ramseyMidpoint11Paths2_checked ramseyMidpoint11Paths3_checked

private def ramseyMidpoint11Join2 := ramseyMidpoint11Paths4 ++ ramseyMidpoint11Paths5
private theorem ramseyMidpoint11Join2_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (143919/6400)
      ramseyMidpoint11Join2 = true := ramseyCellCheck_append ramseyMidpoint11Paths4_checked ramseyMidpoint11Paths5_checked

private def ramseyMidpoint11Join3 := ramseyMidpoint11Join0 ++ ramseyMidpoint11Join1
private theorem ramseyMidpoint11Join3_checked :
    ramseyCellCheck 33 (337/800) (563/80) (143919/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join3 = true := ramseyCellCheck_append ramseyMidpoint11Join0_checked ramseyMidpoint11Join1_checked

private def ramseyMidpoint11Join4 := ramseyMidpoint11Join3 ++ ramseyMidpoint11Join2
private theorem ramseyMidpoint11Join4_checked :
    ramseyCellCheck 33 (337/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint11Join4 = true := ramseyCellCheck_append ramseyMidpoint11Join3_checked ramseyMidpoint11Join2_checked

private theorem ramseyMidpoint11 : ramseyMaxGap 33 22 (337/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint11Join4_checked
  have h := ramseyBound_of_numericCover 33 (337/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab11 :
    ∀ u ∈ Set.Icc ((33/80) : ℝ) (43/100), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (33/80) (43/100)
  convert ramseyMidpoint11 using 1 <;> norm_num

private def ramseyMidpoint12Paths0 : List (RamseyCell 22) := [
  ⟨(73/160), [(8,1), (7,1), (6,1), (10,2), (4,1), (3,1)]⟩,
  ⟨(5071/4800), [(14,3), (7,1), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(9283/4800), [(7,1), (13,3), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(19399/7200), [(6,1), (12,3), (5,1), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(2531/800), [(12,3), (18,6), (21,8), (11,3), (13,4), (10,3), (1,1)]⟩,
  ⟨(53189/13600), [(5,1), (8,2), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(27823/6400), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(7591/1600), [(8,2), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(16303/3200), [(4,1), (12,4), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(1799/320), [(10,3), (7,2), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(19111/3200), [(4,1), (17,7), (9,3), (11,4), (2,1), (8,3), (1,1)]⟩,
  ⟨(10399/1600), [(7,2), (9,3), (6,2), (2,1), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint12Paths0_checked :
    ramseyCellCheck 33 (351/800) (563/80) (10399/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Paths0 = true := by decide +kernel

private def ramseyMidpoint12Paths1 : List (RamseyCell 22) := [
  ⟨(21919/3200), [(9,3), (3,1), (16,7), (8,3), (10,4), (1,1), (7,3)]⟩,
  ⟨(11519/1600), [(9,3), (19,9), (6,2), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(103457/13600), [(6,2), (8,3), (5,2), (15,7), (1,1), (4,2)]⟩,
  ⟨(24727/3200), [(3,1), (10,4), (15,7), (7,3), (9,4)]⟩,
  ⟨(12923/1600), [(14,6), (12,5), (18,9), (5,2), (7,3), (4,2)]⟩,
  ⟨(5507/640), [(12,5), (15,7), (19,10), (13,6), (9,4), (4,2), (14,7), (6,3)]⟩,
  ⟨(65317/7200), [(10,4), (19,10), (13,6), (11,5), (17,9), (4,2), (6,3)]⟩,
  ⟨(61807/6400), [(20,11), (21,12), (11,5), (14,7), (18,10), (15,8), (8,4)]⟩,
  ⟨(8147/800), [(5,2), (2,1), (12,6), (10,5), (13,7), (3,2)]⟩,
  ⟨(67423/6400), [(7,3), (2,1), (20,12), (4,2), (13,7), (17,10), (3,2)]⟩,
  ⟨(71071/6400), [(5,2), (15,8), (21,13), (2,1), (4,2), (1,1), (11,6), (3,2)]⟩,
  ⟨(28237/2400), [(16,9), (10,5), (17,10), (18,11), (19,12), (20,13), (9,5), (3,2)]⟩
]
private theorem ramseyMidpoint12Paths1_checked :
    ramseyCellCheck 33 (351/800) (563/80) (28237/2400) (⟨0, by decide⟩ : Fin 22) (10399/1600)
      ramseyMidpoint12Paths1 = true := by decide +kernel

private def ramseyMidpoint12Paths2 : List (RamseyCell 22) := [
  ⟨(15731/1280), [(17,10), (18,11), (8,4), (11,6), (15,9), (12,7), (5,3)]⟩,
  ⟨(30343/2400), [(8,4), (6,3), (15,9), (9,5), (7,4), (10,6)]⟩,
  ⟨(32449/2400), [(11,6), (15,9), (16,10), (17,11), (18,12), (7,4), (10,6), (14,9), (8,5)]⟩,
  ⟨(6911/480), [(12,7), (9,5), (13,8), (7,4), (14,9), (15,10), (16,11), (17,12), (6,4)]⟩,
  ⟨(36661/2400), [(2,1), (14,9), (15,10), (16,11), (5,3), (8,5), (12,8), (6,4), (4,3)]⟩,
  ⟨(38767/2400), [(7,4), (11,7), (5,3), (12,8), (13,9), (14,10), (15,11), (4,3)]⟩,
  ⟨(40873/2400), [(12,8), (13,9), (14,10), (3,2), (6,4), (10,7), (4,3), (2,2)]⟩,
  ⟨(84271/4800), [(5,3), (9,6), (3,2), (10,7), (11,8), (12,9), (2,2)]⟩,
  ⟨(42979/2400), [(9,6), (3,2), (1,1), (7,5), (13,10), (8,6)]⟩,
  ⟨(88483/4800), [(9,6), (10,7), (11,8), (1,1), (4,3), (8,6), (2,2)]⟩,
  ⟨(9017/480), [(6,4), (12,9), (14,11), (8,6), (2,2)]⟩,
  ⟨(31403/1600), [(3,2), (7,5), (1,1), (8,6), (9,7), (10,8), (11,9)]⟩
]
private theorem ramseyMidpoint12Paths2_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31403/1600) (⟨0, by decide⟩ : Fin 22) (28237/2400)
      ramseyMidpoint12Paths2 = true := by decide +kernel

private def ramseyMidpoint12Paths3 : List (RamseyCell 22) := [
  ⟨(176339/8800), [(7,5), (8,6), (9,7), (10,8), (2,2), (12,10)]⟩,
  ⟨(55771/2720), [(7,5), (8,6), (9,7), (10,8), (12,10), (6,5)]⟩,
  ⟨(184061/8800), [(8,6), (9,7), (1,1), (11,9), (13,11), (6,5), (7,6)]⟩,
  ⟨(118819/5600), [(8,6), (9,7), (10,8), (5,4), (2,2), (6,5), (7,6)]⟩,
  ⟨(10379/480), [(9,7), (11,9), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(35279/1600), [(4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(54001/2400), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(36683/1600), [(4,3), (5,4), (6,5), (7,6), (8,7), (3,3)]⟩,
  ⟨(56107/2400), [(5,4), (1,1), (7,6), (9,8), (3,3), (4,4)]⟩,
  ⟨(152239/6400), [(5,4), (21,21), (15,14), (13,12), (19,19), (3,3), (4,4)]⟩,
  ⟨(58213/2400), [(6,5), (8,7), (2,2), (3,3), (4,4)]⟩,
  ⟨(31571/1280), [(6,5), (12,11), (18,18), (2,2), (3,3), (4,4)]⟩
]
private theorem ramseyMidpoint12Paths3_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) (31403/1600)
      ramseyMidpoint12Paths3 = true := by decide +kernel

private def ramseyMidpoint12Paths4 : List (RamseyCell 22) := [
  ⟨(60319/2400), [(7,6), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(163471/6400), [(17,17), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(2497/96), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(169087/6400), [(15,15), (14,14), (13,13), (12,12), (10,10), (16,17)]⟩,
  ⟨(64531/2400), [(14,14), (13,13), (12,12), (11,11), (16,17), (19,21), (15,16)]⟩,
  ⟨(21851/800), [(13,13), (17,18), (11,11), (9,9), (15,16), (14,15)]⟩,
  ⟨(379391/13600), [(12,12), (11,11), (10,10), (15,16), (21,24), (14,15), (13,14), (17,19)]⟩,
  ⟨(22553/800), [(16,17), (10,10), (8,8), (14,15), (13,14), (12,13)]⟩,
  ⟨(18539/640), [(15,16), (18,20), (14,15), (17,19), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(23651/800), [(7,7), (13,14), (19,22), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(23957/800), [(6,6), (12,13), (11,12), (10,11), (14,16), (8,9)]⟩,
  ⟨(24353/800), [(4,4), (18,21), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩
]
private theorem ramseyMidpoint12Paths4_checked :
    ramseyCellCheck 33 (351/800) (563/80) (24353/800) (⟨0, by decide⟩ : Fin 22) (31571/1280)
      ramseyMidpoint12Paths4 = true := by decide +kernel

private def ramseyMidpoint12Paths5 : List (RamseyCell 22) := [
  ⟨(24659/800), [(5,5), (11,12), (10,11), (9,10), (13,15), (7,8)]⟩,
  ⟨(30167/960), [(3,3), (17,20), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(155047/4800), [(10,11), (16,19), (9,10), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨33, [(9,10), (15,18), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint12Paths5_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (24353/800)
      ramseyMidpoint12Paths5 = true := by decide +kernel

private def ramseyMidpoint12Join0 := ramseyMidpoint12Paths0 ++ ramseyMidpoint12Paths1
private theorem ramseyMidpoint12Join0_checked :
    ramseyCellCheck 33 (351/800) (563/80) (28237/2400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join0 = true := ramseyCellCheck_append ramseyMidpoint12Paths0_checked ramseyMidpoint12Paths1_checked

private def ramseyMidpoint12Join1 := ramseyMidpoint12Paths2 ++ ramseyMidpoint12Paths3
private theorem ramseyMidpoint12Join1_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) (28237/2400)
      ramseyMidpoint12Join1 = true := ramseyCellCheck_append ramseyMidpoint12Paths2_checked ramseyMidpoint12Paths3_checked

private def ramseyMidpoint12Join2 := ramseyMidpoint12Paths4 ++ ramseyMidpoint12Paths5
private theorem ramseyMidpoint12Join2_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) (31571/1280)
      ramseyMidpoint12Join2 = true := ramseyCellCheck_append ramseyMidpoint12Paths4_checked ramseyMidpoint12Paths5_checked

private def ramseyMidpoint12Join3 := ramseyMidpoint12Join0 ++ ramseyMidpoint12Join1
private theorem ramseyMidpoint12Join3_checked :
    ramseyCellCheck 33 (351/800) (563/80) (31571/1280) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join3 = true := ramseyCellCheck_append ramseyMidpoint12Join0_checked ramseyMidpoint12Join1_checked

private def ramseyMidpoint12Join4 := ramseyMidpoint12Join3 ++ ramseyMidpoint12Join2
private theorem ramseyMidpoint12Join4_checked :
    ramseyCellCheck 33 (351/800) (563/80) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint12Join4 = true := ramseyCellCheck_append ramseyMidpoint12Join3_checked ramseyMidpoint12Join2_checked

private theorem ramseyMidpoint12 : ramseyMaxGap 33 22 (351/800) ≤ (563/80) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint12Join4_checked
  have h := ramseyBound_of_numericCover 33 (351/800) (563/80) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab12 :
    ∀ u ∈ Set.Icc ((43/100) : ℝ) (179/400), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (43/100) (179/400)
  convert ramseyMidpoint12 using 1 <;> norm_num

private def ramseyMidpoint13Paths0 : List (RamseyCell 22) := [
  ⟨(2501/3200), [(8,1), (14,3), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(29487/17600), [(7,1), (13,3), (6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11549/4800), [(6,1), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(4467/1600), [(12,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(11177/3200), [(9,2), (5,1), (11,3), (4,1), (3,1), (2,1), (1,1)]⟩,
  ⟨(51999/12800), [(11,3), (13,4), (4,1), (3,1), (2,1), (9,3)]⟩,
  ⟨(123519/27200), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(30639/6400), [(18,7), (10,3), (12,4), (3,1), (6,2), (13,5)]⟩,
  ⟨(148101/27200), [(10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(36423/6400), [(4,1), (17,7), (9,3), (11,4), (2,1), (5,2)]⟩,
  ⟨(172683/27200), [(7,2), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(42207/6400), [(11,4), (16,7), (8,3), (10,4), (1,1)]⟩
]
private theorem ramseyMidpoint13Paths0_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42207/6400) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Paths0 = true := by decide +kernel

private def ramseyMidpoint13Paths1 : List (RamseyCell 22) := [
  ⟨(150249/20800), [(9,3), (16,7), (6,2), (8,3), (5,2), (1,1), (7,3)]⟩,
  ⟨(47991/6400), [(3,1), (10,4), (15,7), (7,3), (9,4)]⟩,
  ⟨(169047/20800), [(14,6), (12,5), (15,7), (5,2), (7,3), (4,2)]⟩,
  ⟨(2151/256), [(8,3), (19,10), (13,6), (9,4), (14,7), (6,3)]⟩,
  ⟨(14069/1600), [(19,10), (13,6), (5,2), (9,4), (4,2), (12,6)]⟩,
  ⟨(119631/12800), [(13,6), (11,5), (14,7), (18,10), (4,2), (6,3)]⟩,
  ⟨(3103/320), [(3,1), (5,2), (18,10), (12,6), (4,2), (8,4)]⟩,
  ⟨(23199/2240), [(14,7), (18,10), (19,11), (20,12), (16,9), (13,7), (17,10), (3,2)]⟩,
  ⟨(139503/12800), [(9,4), (12,6), (2,1), (4,2), (1,1), (11,6), (3,2)]⟩,
  ⟨(128307/11200), [(16,9), (10,5), (8,4), (14,8), (20,13), (9,5), (3,2)]⟩,
  ⟨(136239/11200), [(10,5), (18,11), (14,8), (11,6), (15,9), (12,7), (5,3)]⟩,
  ⟨(40923/3200), [(8,4), (15,9), (16,10), (17,11), (18,12), (20,14)]⟩
]
private theorem ramseyMidpoint13Paths1_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (40923/3200) (⟨0, by decide⟩ : Fin 22) (42207/6400)
      ramseyMidpoint13Paths1 = true := by decide +kernel

private def ramseyMidpoint13Paths2 : List (RamseyCell 22) := [
  ⟨(21299/1600), [(6,3), (12,7), (18,12), (20,14), (14,9), (8,5)]⟩,
  ⟨(4549/320), [(12,7), (19,13), (13,8), (14,9), (15,10), (16,11), (17,12), (6,4)]⟩,
  ⟨(24191/1600), [(2,1), (14,9), (15,10), (16,11), (18,13), (12,8), (6,4), (4,3)]⟩,
  ⟨(25637/1600), [(7,4), (11,7), (12,8), (13,9), (14,10), (15,11), (4,3)]⟩,
  ⟨(27083/1600), [(12,8), (13,9), (14,10), (16,12), (10,7), (4,3), (2,2)]⟩,
  ⟨(28529/1600), [(5,3), (9,6), (10,7), (11,8), (12,9), (13,10), (8,6)]⟩,
  ⟨(1199/64), [(10,7), (11,8), (12,9), (14,11), (8,6), (2,2)]⟩,
  ⟨(593679/30400), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(32313/1600), [(7,5), (8,6), (9,7), (10,8), (11,9), (6,5)]⟩,
  ⟨(32867/1600), [(8,6), (4,3), (10,8), (12,10), (6,5)]⟩,
  ⟨(233907/11200), [(8,6), (4,3), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(34081/1600), [(9,7), (11,9), (5,4), (2,2), (7,6)]⟩
]
private theorem ramseyMidpoint13Paths2_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (34081/1600) (⟨0, by decide⟩ : Fin 22) (40923/3200)
      ramseyMidpoint13Paths2 = true := by decide +kernel

private def ramseyMidpoint13Paths3 : List (RamseyCell 22) := [
  ⟨(69711/3200), [(4,3), (1,1), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(35527/1600), [(4,3), (1,1), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(72603/3200), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(36973/1600), [(5,4), (1,1), (7,6), (9,8), (3,3)]⟩,
  ⟨(301167/12800), [(5,4), (1,1), (7,6), (2,2), (19,19), (3,3), (4,4)]⟩,
  ⟨(38419/1600), [(5,4), (6,5), (8,7), (2,2), (3,3), (4,4)]⟩,
  ⟨(62547/2560), [(6,5), (1,1), (18,18), (2,2), (3,3), (4,4)]⟩,
  ⟨(7973/320), [(7,6), (1,1), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(284517/11200), [(17,17), (16,16), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(41311/1600), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(294639/11200), [(15,15), (14,14), (13,13), (17,18), (20,22), (16,17), (19,21)]⟩,
  ⟨(42757/1600), [(1,1), (2,2), (11,11), (8,8), (15,16)]⟩
]
private theorem ramseyMidpoint13Paths3_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) (34081/1600)
      ramseyMidpoint13Paths3 = true := by decide +kernel

private def ramseyMidpoint13Paths4 : List (RamseyCell 22) := [
  ⟨(304761/11200), [(13,13), (12,12), (11,11), (9,9), (15,16), (14,15)]⟩,
  ⟨(576243/20800), [(1,1), (10,10), (7,7), (14,15), (13,14)]⟩,
  ⟨(362271/12800), [(1,1), (9,9), (14,15), (13,14), (12,13), (16,18)]⟩,
  ⟨(46707/1600), [(9,9), (7,7), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(48153/1600), [(6,6), (12,13), (11,12), (10,11), (9,10), (8,9)]⟩,
  ⟨(3977/128), [(5,5), (11,12), (17,20), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(102317/3200), [(10,11), (16,19), (9,10), (8,9), (7,8), (6,7), (5,6)]⟩,
  ⟨(105209/3200), [(9,10), (15,18), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨33, [(8,9), (7,8), (6,7), (18,23), (4,5)]⟩
]
private theorem ramseyMidpoint13Paths4_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (42757/1600)
      ramseyMidpoint13Paths4 = true := by decide +kernel

private def ramseyMidpoint13Join0 := ramseyMidpoint13Paths0 ++ ramseyMidpoint13Paths1
private theorem ramseyMidpoint13Join0_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (40923/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join0 = true := ramseyCellCheck_append ramseyMidpoint13Paths0_checked ramseyMidpoint13Paths1_checked

private def ramseyMidpoint13Join1 := ramseyMidpoint13Paths2 ++ ramseyMidpoint13Paths3
private theorem ramseyMidpoint13Join1_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) (40923/3200)
      ramseyMidpoint13Join1 = true := ramseyCellCheck_append ramseyMidpoint13Paths2_checked ramseyMidpoint13Paths3_checked

private def ramseyMidpoint13Join2 := ramseyMidpoint13Join0 ++ ramseyMidpoint13Join1
private theorem ramseyMidpoint13Join2_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) (42757/1600) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join2 = true := ramseyCellCheck_append ramseyMidpoint13Join0_checked ramseyMidpoint13Join1_checked

private def ramseyMidpoint13Join3 := ramseyMidpoint13Join2 ++ ramseyMidpoint13Paths4
private theorem ramseyMidpoint13Join3_checked :
    ramseyCellCheck 33 (723/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint13Join3 = true := ramseyCellCheck_append ramseyMidpoint13Join2_checked ramseyMidpoint13Paths4_checked

private theorem ramseyMidpoint13 : ramseyMaxGap 33 22 (723/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint13Join3_checked
  have h := ramseyBound_of_numericCover 33 (723/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab13 :
    ∀ u ∈ Set.Icc ((179/400) : ℝ) (73/160), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (179/400) (73/160)
  convert ramseyMidpoint13 using 1 <;> norm_num

private def ramseyMidpoint14Paths0 : List (RamseyCell 22) := [
  ⟨(1829/3200), [(8,1), (7,1), (6,1), (5,1), (4,1), (3,1)]⟩,
  ⟨(34767/30400), [(7,1), (13,3), (15,4), (9,2), (3,1), (2,1)]⟩,
  ⟨(22911/12800), [(13,3), (10,2), (6,1), (5,1), (4,1), (8,2), (2,1)]⟩,
  ⟨(13681/5440), [(6,1), (12,3), (5,1), (4,1), (3,1), (2,1)]⟩,
  ⟨(87567/30400), [(9,2), (5,1), (11,3), (13,4), (7,2), (1,1)]⟩,
  ⟨(112361/30400), [(5,1), (8,2), (4,1), (3,1), (2,1), (6,2)]⟩,
  ⟨(118521/27200), [(8,2), (4,1), (10,3), (3,1), (2,1), (1,1)]⟩,
  ⟨(50917/11200), [(8,2), (4,1), (7,2), (3,1), (2,1), (1,1)]⟩,
  ⟨(143579/27200), [(10,3), (7,2), (3,1), (9,3), (2,1), (1,1)]⟩,
  ⟨(12247/2240), [(7,2), (3,1), (6,2), (2,1), (1,1)]⟩,
  ⟨(168637/27200), [(7,2), (9,3), (6,2), (2,1), (8,3), (1,1)]⟩,
  ⟨(71553/11200), [(9,3), (6,2), (2,1), (5,2), (1,1)]⟩
]
private theorem ramseyMidpoint14Paths0_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (71553/11200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Paths0 = true := by decide +kernel

private def ramseyMidpoint14Paths1 : List (RamseyCell 22) := [
  ⟨(146791/20800), [(9,3), (16,7), (6,2), (8,3), (5,2), (1,1)]⟩,
  ⟨(81871/11200), [(6,2), (8,3), (5,2), (1,1), (4,2)]⟩,
  ⟨(102111/12800), [(14,6), (12,5), (15,7), (5,2), (7,3), (4,2)]⟩,
  ⟨(92189/11200), [(3,1), (19,10), (5,2), (7,3), (4,2)]⟩,
  ⟨(37023/4160), [(19,10), (20,11), (13,6), (11,5), (14,7), (4,2), (6,3)]⟩,
  ⟨(58551/6400), [(13,6), (5,2), (7,3), (18,10), (4,2), (6,3)]⟩,
  ⟨(204277/20800), [(3,1), (11,5), (18,10), (19,11), (12,6), (10,5), (13,7)]⟩,
  ⟨(22807/2240), [(9,4), (15,8), (21,13), (4,2), (1,1), (17,10), (3,2)]⟩,
  ⟨(3457/320), [(9,4), (12,6), (2,1), (10,5), (17,10), (18,11), (11,6), (3,2)]⟩,
  ⟨(18043/1600), [(16,9), (10,5), (8,4), (14,8), (20,13), (9,5)]⟩,
  ⟨(134671/11200), [(10,5), (18,11), (19,12), (21,14), (15,9), (1,1), (3,2)]⟩,
  ⟨(40363/3200), [(8,4), (15,9), (16,10), (9,5), (7,4), (10,6)]⟩
]
private theorem ramseyMidpoint14Paths1_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (40363/3200) (⟨0, by decide⟩ : Fin 22) (71553/11200)
      ramseyMidpoint14Paths1 = true := by decide +kernel

private def ramseyMidpoint14Paths2 : List (RamseyCell 22) := [
  ⟨(20991/1600), [(6,3), (12,7), (18,12), (21,15), (14,9), (8,5)]⟩,
  ⟨(379837/27200), [(12,7), (19,13), (13,8), (14,9), (15,10), (16,11), (17,12)]⟩,
  ⟨(23143/1600), [(13,8), (14,9), (7,4), (5,3), (8,5), (12,8), (6,4)]⟩,
  ⟨(24617/1600), [(10,6), (16,11), (11,7), (8,5), (12,8), (13,9), (6,4), (4,3)]⟩,
  ⟨(26091/1600), [(11,7), (12,8), (13,9), (14,10), (15,11), (10,7), (4,3)]⟩,
  ⟨(5513/320), [(13,9), (14,10), (9,6), (6,4), (10,7), (11,8), (4,3), (2,2)]⟩,
  ⟨(57577/3200), [(9,6), (10,7), (11,8), (7,5), (13,10), (14,11), (2,2)]⟩,
  ⟨(5967/320), [(6,4), (12,9), (7,5), (17,14), (8,6), (2,2)]⟩,
  ⟨(248719/12800), [(3,2), (7,5), (8,6), (9,7), (10,8), (11,9)]⟩,
  ⟨(31893/1600), [(7,5), (8,6), (9,7), (10,8), (2,2), (13,11)]⟩,
  ⟨(420581/20800), [(3,2), (8,6), (1,1), (10,8), (12,10), (6,5)]⟩,
  ⟨(231163/11200), [(8,6), (9,7), (10,8), (12,10), (2,2), (6,5), (7,6)]⟩
]
private theorem ramseyMidpoint14Paths2_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (231163/11200) (⟨0, by decide⟩ : Fin 22) (40363/3200)
      ramseyMidpoint14Paths2 = true := by decide +kernel

private def ramseyMidpoint14Paths3 : List (RamseyCell 22) := [
  ⟨(640361/30400), [(8,6), (9,7), (1,1), (5,4), (6,5), (7,6)]⟩,
  ⟨(241481/11200), [(4,3), (1,1), (5,4), (6,5), (7,6), (3,3)]⟩,
  ⟨(668367/30400), [(4,3), (5,4), (6,5), (7,6), (8,7)]⟩,
  ⟨(251799/11200), [(4,3), (5,4), (6,5), (2,2), (8,7), (3,3)]⟩,
  ⟨(696373/30400), [(4,3), (5,4), (6,5), (7,6), (9,8), (3,3)]⟩,
  ⟨(298703/12800), [(5,4), (1,1), (7,6), (10,9), (3,3), (4,4)]⟩,
  ⟨(1525/64), [(5,4), (6,5), (8,7), (2,2), (3,3), (4,4)]⟩,
  ⟨(54487/2240), [(14,13), (13,12), (18,18), (17,17), (3,3), (4,4)]⟩,
  ⟨(39599/1600), [(7,6), (1,1), (2,2), (3,3), (4,4)]⟩,
  ⟨(282753/11200), [(17,17), (16,16), (2,2), (3,3), (4,4), (5,5)]⟩,
  ⟨(41073/1600), [(1,1), (2,2), (3,3), (4,4), (6,6)]⟩,
  ⟨(293071/11200), [(1,1), (2,2), (3,3), (11,11), (16,17), (19,21)]⟩
]
private theorem ramseyMidpoint14Paths3_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) (231163/11200)
      ramseyMidpoint14Paths3 = true := by decide +kernel

private def ramseyMidpoint14Paths4 : List (RamseyCell 22) := [
  ⟨(110943/4160), [(14,14), (13,13), (17,18), (11,11), (6,6), (15,16), (21,24)]⟩,
  ⟨(303389/11200), [(1,1), (2,2), (10,10), (15,16), (14,15)]⟩,
  ⟨(573877/20800), [(12,12), (11,11), (10,10), (5,5), (14,15), (13,14)]⟩,
  ⟨(360479/12800), [(1,1), (2,2), (5,5), (20,23), (13,14), (12,13), (16,18)]⟩,
  ⟨(46259/1600), [(9,9), (7,7), (13,14), (12,13), (11,12), (10,11)]⟩,
  ⟨(330999/11200), [(1,1), (5,5), (12,13), (11,12), (10,11), (9,10)]⟩,
  ⟨(631781/20800), [(6,6), (12,13), (15,17), (11,12), (10,11), (9,10), (8,9), (7,8)]⟩,
  ⟨(650943/20800), [(11,12), (14,16), (10,11), (9,10), (8,9), (7,8), (6,7)]⟩,
  ⟨(134021/4160), [(2,2), (16,19), (13,15), (9,10), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩,
  ⟨33, [(15,18), (12,14), (8,9), (7,8), (6,7), (5,6), (4,5)]⟩
]
private theorem ramseyMidpoint14Paths4_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) (293071/11200)
      ramseyMidpoint14Paths4 = true := by decide +kernel

private def ramseyMidpoint14Join0 := ramseyMidpoint14Paths0 ++ ramseyMidpoint14Paths1
private theorem ramseyMidpoint14Join0_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (40363/3200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join0 = true := ramseyCellCheck_append ramseyMidpoint14Paths0_checked ramseyMidpoint14Paths1_checked

private def ramseyMidpoint14Join1 := ramseyMidpoint14Paths2 ++ ramseyMidpoint14Paths3
private theorem ramseyMidpoint14Join1_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) (40363/3200)
      ramseyMidpoint14Join1 = true := ramseyCellCheck_append ramseyMidpoint14Paths2_checked ramseyMidpoint14Paths3_checked

private def ramseyMidpoint14Join2 := ramseyMidpoint14Join0 ++ ramseyMidpoint14Join1
private theorem ramseyMidpoint14Join2_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) (293071/11200) (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join2 = true := ramseyCellCheck_append ramseyMidpoint14Join0_checked ramseyMidpoint14Join1_checked

private def ramseyMidpoint14Join3 := ramseyMidpoint14Join2 ++ ramseyMidpoint14Paths4
private theorem ramseyMidpoint14Join3_checked :
    ramseyCellCheck 33 (737/1600) (1203/160) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramseyMidpoint14Join3 = true := ramseyCellCheck_append ramseyMidpoint14Join2_checked ramseyMidpoint14Paths4_checked

private theorem ramseyMidpoint14 : ramseyMaxGap 33 22 (737/1600) ≤ (1203/160) := by
  have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramseyMidpoint14Join3_checked
  have h := ramseyBound_of_numericCover 33 (737/1600) (1203/160) 22 (by norm_num)
    (by decide) (by norm_num) hcover
  norm_num at h
  exact h

theorem ramseySlab14 :
    ∀ u ∈ Set.Icc ((73/160) : ℝ) (93/200), ramseyMaxGap 33 22 u ≤ 8 := by
  apply ramseySlab (73/160) (93/200)
  convert ramseyMidpoint14 using 1 <;> norm_num
