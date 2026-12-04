import Kepler.Analytic.Cells.OpenQ13R3

/-!
# (Q13) from the 230 entries `OXLZLEZ 6346351218 i n`

Written by `gen/gen_q13.py`. The boxes of the 46 records, in the variables `(y₁, c₀, c₁, c₂, c₃)` (the spine, the
edge of the `β`-cell opposite the spine, the edges of the three quarters opposite the spine; dyadic subintervals
in the edge lengths), are the leaves of a tree of cuts of `[2h₋, 2h₊] × [2h₋, 2h₊] × [2, 2h₋]³` (checked by the
script: every leaf is the box of exactly one record). `q13_cover` follows the tree with `le_total` and applies
the record lemma at each leaf. This is the coverage check of `ox3q1h.py`; the matching of the coefficients is
checked by `linarith` in the record lemmas.
-/

namespace Kepler

open scoped Real

namespace Cells

open Ineq Kepler.Nonlinear

/-- The entries `OXLZLEZ 6346351218 i n` (`i = 0, …, 4`, `n = 0, …, 45`). -/
structure EntriesOX : Prop where
  e338 : Entry0338
  e339 : Entry0339
  e340 : Entry0340
  e341 : Entry0341
  e342 : Entry0342
  e343 : Entry0343
  e344 : Entry0344
  e345 : Entry0345
  e346 : Entry0346
  e347 : Entry0347
  e348 : Entry0348
  e349 : Entry0349
  e350 : Entry0350
  e351 : Entry0351
  e352 : Entry0352
  e353 : Entry0353
  e354 : Entry0354
  e355 : Entry0355
  e356 : Entry0356
  e357 : Entry0357
  e358 : Entry0358
  e359 : Entry0359
  e360 : Entry0360
  e361 : Entry0361
  e362 : Entry0362
  e363 : Entry0363
  e364 : Entry0364
  e365 : Entry0365
  e366 : Entry0366
  e367 : Entry0367
  e368 : Entry0368
  e369 : Entry0369
  e370 : Entry0370
  e371 : Entry0371
  e372 : Entry0372
  e373 : Entry0373
  e374 : Entry0374
  e375 : Entry0375
  e376 : Entry0376
  e377 : Entry0377
  e378 : Entry0378
  e379 : Entry0379
  e380 : Entry0380
  e381 : Entry0381
  e382 : Entry0382
  e383 : Entry0383
  e384 : Entry0384
  e385 : Entry0385
  e386 : Entry0386
  e387 : Entry0387
  e388 : Entry0388
  e389 : Entry0389
  e390 : Entry0390
  e391 : Entry0391
  e392 : Entry0392
  e393 : Entry0393
  e394 : Entry0394
  e395 : Entry0395
  e396 : Entry0396
  e397 : Entry0397
  e398 : Entry0398
  e399 : Entry0399
  e400 : Entry0400
  e401 : Entry0401
  e402 : Entry0402
  e403 : Entry0403
  e404 : Entry0404
  e405 : Entry0405
  e406 : Entry0406
  e407 : Entry0407
  e408 : Entry0408
  e409 : Entry0409
  e410 : Entry0410
  e411 : Entry0411
  e412 : Entry0412
  e413 : Entry0413
  e414 : Entry0414
  e415 : Entry0415
  e416 : Entry0416
  e417 : Entry0417
  e418 : Entry0418
  e419 : Entry0419
  e420 : Entry0420
  e421 : Entry0421
  e422 : Entry0422
  e423 : Entry0423
  e424 : Entry0424
  e425 : Entry0425
  e426 : Entry0426
  e427 : Entry0427
  e428 : Entry0428
  e429 : Entry0429
  e430 : Entry0430
  e431 : Entry0431
  e432 : Entry0432
  e433 : Entry0433
  e434 : Entry0434
  e435 : Entry0435
  e436 : Entry0436
  e437 : Entry0437
  e438 : Entry0438
  e439 : Entry0439
  e440 : Entry0440
  e441 : Entry0441
  e442 : Entry0442
  e443 : Entry0443
  e444 : Entry0444
  e445 : Entry0445
  e446 : Entry0446
  e447 : Entry0447
  e448 : Entry0448
  e449 : Entry0449
  e450 : Entry0450
  e451 : Entry0451
  e452 : Entry0452
  e453 : Entry0453
  e454 : Entry0454
  e455 : Entry0455
  e456 : Entry0456
  e457 : Entry0457
  e458 : Entry0458
  e459 : Entry0459
  e460 : Entry0460
  e461 : Entry0461
  e462 : Entry0462
  e463 : Entry0463
  e464 : Entry0464
  e465 : Entry0465
  e466 : Entry0466
  e467 : Entry0467
  e468 : Entry0468
  e469 : Entry0469
  e470 : Entry0470
  e471 : Entry0471
  e472 : Entry0472
  e473 : Entry0473
  e474 : Entry0474
  e475 : Entry0475
  e476 : Entry0476
  e477 : Entry0477
  e478 : Entry0478
  e479 : Entry0479
  e480 : Entry0480
  e481 : Entry0481
  e482 : Entry0482
  e483 : Entry0483
  e484 : Entry0484
  e485 : Entry0485
  e486 : Entry0486
  e487 : Entry0487
  e488 : Entry0488
  e489 : Entry0489
  e490 : Entry0490
  e491 : Entry0491
  e492 : Entry0492
  e493 : Entry0493
  e494 : Entry0494
  e495 : Entry0495
  e496 : Entry0496
  e497 : Entry0497
  e498 : Entry0498
  e499 : Entry0499
  e500 : Entry0500
  e501 : Entry0501
  e502 : Entry0502
  e503 : Entry0503
  e504 : Entry0504
  e505 : Entry0505
  e506 : Entry0506
  e507 : Entry0507
  e508 : Entry0508
  e509 : Entry0509
  e510 : Entry0510
  e511 : Entry0511
  e512 : Entry0512
  e513 : Entry0513
  e514 : Entry0514
  e515 : Entry0515
  e516 : Entry0516
  e517 : Entry0517
  e518 : Entry0518
  e519 : Entry0519
  e520 : Entry0520
  e521 : Entry0521
  e522 : Entry0522
  e523 : Entry0523
  e524 : Entry0524
  e525 : Entry0525
  e526 : Entry0526
  e527 : Entry0527
  e528 : Entry0528
  e529 : Entry0529
  e530 : Entry0530
  e531 : Entry0531
  e532 : Entry0532
  e533 : Entry0533
  e534 : Entry0534
  e535 : Entry0535
  e536 : Entry0536
  e537 : Entry0537
  e538 : Entry0538
  e539 : Entry0539
  e540 : Entry0540
  e541 : Entry0541
  e542 : Entry0542
  e543 : Entry0543
  e544 : Entry0544
  e545 : Entry0545
  e546 : Entry0546
  e547 : Entry0547
  e548 : Entry0548
  e549 : Entry0549
  e550 : Entry0550
  e551 : Entry0551
  e552 : Entry0552
  e553 : Entry0553
  e554 : Entry0554
  e555 : Entry0555
  e556 : Entry0556
  e557 : Entry0557
  e558 : Entry0558
  e559 : Entry0559
  e560 : Entry0560
  e561 : Entry0561
  e562 : Entry0562
  e563 : Entry0563
  e564 : Entry0564
  e565 : Entry0565
  e566 : Entry0566
  e567 : Entry0567

set_option maxHeartbeats 4000000 in
/-- The 46 records cover the configurations of (Q13). -/
theorem q13_cover (E : EntriesOX) {y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ}
    (hq : Q13Hyp y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3) :
    0 < g4 y1 a0 a1 c0 b1 b0 + g4 y1 a1 a2 c1 b2 b1 + g4 y1 a2 a3 c2 b3 b2 + g4 y1 a3 a0 c3 b0 b3 := by
  rcases le_total y1 ((2 : ℝ) * (1.26 : ℝ)) with t1 | t1
  · rcases le_total c0 ((2 : ℝ) * (1.26 : ℝ)) with t2 | t2
    · rcases le_total c3 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t3 | t3
      · rcases le_total c2 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t4 | t4
        · rcases le_total c1 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t5 | t5
          · exact oxRec7 E.e381 E.e427 E.e473 E.e519 E.e565 hq hq.y1lo t1 hq.c0lo t2 hq.c1lo t5 hq.c2lo t4 hq.c3lo t3
          · exact oxRec6 E.e380 E.e426 E.e472 E.e518 E.e564 hq hq.y1lo t1 hq.c0lo t2 t5 hq.c1hi hq.c2lo t4 hq.c3lo t3
        · exact oxRec5 E.e379 E.e425 E.e471 E.e517 E.e563 hq hq.y1lo t1 hq.c0lo t2 hq.c1lo hq.c1hi t4 hq.c2hi hq.c3lo t3
      · exact oxRec4 E.e372 E.e418 E.e464 E.e510 E.e556 hq hq.y1lo t1 hq.c0lo t2 hq.c1lo hq.c1hi hq.c2lo hq.c2hi t3 hq.c3hi
    · rcases le_total c3 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t6 | t6
      · rcases le_total c2 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t7 | t7
        · rcases le_total c1 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t8 | t8
          · exact oxRec3 E.e361 E.e407 E.e453 E.e499 E.e545 hq hq.y1lo t1 t2 hq.c0hi hq.c1lo t8 hq.c2lo t7 hq.c3lo t6
          · exact oxRec2 E.e350 E.e396 E.e442 E.e488 E.e534 hq hq.y1lo t1 t2 hq.c0hi t8 hq.c1hi hq.c2lo t7 hq.c3lo t6
        · exact oxRec1 E.e339 E.e385 E.e431 E.e477 E.e523 hq hq.y1lo t1 t2 hq.c0hi hq.c1lo hq.c1hi t7 hq.c2hi hq.c3lo t6
      · exact oxRec0 E.e338 E.e384 E.e430 E.e476 E.e522 hq hq.y1lo t1 t2 hq.c0hi hq.c1lo hq.c1hi hq.c2lo hq.c2hi t6 hq.c3hi
  · rcases le_total c0 ((2 : ℝ) * (1.26 : ℝ)) with t9 | t9
    · rcases le_total c3 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t10 | t10
      · rcases le_total c2 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t11 | t11
        · rcases le_total c1 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t12 | t12
          · rcases le_total y1 ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t13 | t13
            · exact oxRec45 E.e378 E.e424 E.e470 E.e516 E.e562 hq t1 t13 hq.c0lo t9 hq.c1lo t12 hq.c2lo t11 hq.c3lo t10
            · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t14 | t14
              · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t15 | t15
                · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t16 | t16
                  · rcases le_total y1 ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t17 | t17
                    · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t18 | t18
                      · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t19 | t19
                        · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t20 | t20
                          · rcases le_total y1 ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t21 | t21
                            · exact oxRec44 E.e377 E.e423 E.e469 E.e515 E.e561 hq t13 t21 hq.c0lo t9 hq.c1lo t20 hq.c2lo t19 hq.c3lo t18
                            · exact oxRec43 E.e376 E.e422 E.e468 E.e514 E.e560 hq t21 t17 hq.c0lo t9 hq.c1lo t20 hq.c2lo t19 hq.c3lo t18
                          · exact oxRec42 E.e375 E.e421 E.e467 E.e513 E.e559 hq t13 t17 hq.c0lo t9 t20 t16 hq.c2lo t19 hq.c3lo t18
                        · exact oxRec41 E.e374 E.e420 E.e466 E.e512 E.e558 hq t13 t17 hq.c0lo t9 hq.c1lo t16 t19 t15 hq.c3lo t18
                      · exact oxRec40 E.e373 E.e419 E.e465 E.e511 E.e557 hq t13 t17 hq.c0lo t9 hq.c1lo t16 hq.c2lo t15 t18 t14
                    · exact oxRec39 E.e371 E.e417 E.e463 E.e509 E.e555 hq t17 hq.y1hi hq.c0lo t9 hq.c1lo t16 hq.c2lo t15 hq.c3lo t14
                  · exact oxRec38 E.e370 E.e416 E.e462 E.e508 E.e554 hq t13 hq.y1hi hq.c0lo t9 t16 t12 hq.c2lo t15 hq.c3lo t14
                · exact oxRec37 E.e369 E.e415 E.e461 E.e507 E.e553 hq t13 hq.y1hi hq.c0lo t9 hq.c1lo t12 t15 t11 hq.c3lo t14
              · exact oxRec36 E.e368 E.e414 E.e460 E.e506 E.e552 hq t13 hq.y1hi hq.c0lo t9 hq.c1lo t12 hq.c2lo t11 t14 t10
          · exact oxRec35 E.e367 E.e413 E.e459 E.e505 E.e551 hq t1 hq.y1hi hq.c0lo t9 t12 hq.c1hi hq.c2lo t11 hq.c3lo t10
        · exact oxRec34 E.e366 E.e412 E.e458 E.e504 E.e550 hq t1 hq.y1hi hq.c0lo t9 hq.c1lo hq.c1hi t11 hq.c2hi hq.c3lo t10
      · exact oxRec33 E.e365 E.e411 E.e457 E.e503 E.e549 hq t1 hq.y1hi hq.c0lo t9 hq.c1lo hq.c1hi hq.c2lo hq.c2hi t10 hq.c3hi
    · rcases le_total c3 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t22 | t22
      · rcases le_total c2 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t23 | t23
        · rcases le_total c1 (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ)) with t24 | t24
          · rcases le_total y1 ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t25 | t25
            · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t26 | t26
              · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t27 | t27
                · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t28 | t28
                  · rcases le_total c0 ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t29 | t29
                    · exact oxRec32 E.e364 E.e410 E.e456 E.e502 E.e548 hq t1 t25 t9 t29 hq.c1lo t28 hq.c2lo t27 hq.c3lo t26
                    · rcases le_total y1 ((((2 : ℝ) * (1.26 : ℝ)) + ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t30 | t30
                      · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t31 | t31
                        · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t32 | t32
                          · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t33 | t33
                            · rcases le_total c0 ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t34 | t34
                              · exact oxRec31 E.e363 E.e409 E.e455 E.e501 E.e547 hq t1 t30 t29 t34 hq.c1lo t33 hq.c2lo t32 hq.c3lo t31
                              · rcases le_total y1 ((((2 : ℝ) * (1.26 : ℝ)) + ((((2 : ℝ) * (1.26 : ℝ)) + ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t35 | t35
                                · exact oxRec30 E.e362 E.e408 E.e454 E.e500 E.e546 hq t1 t35 t34 hq.c0hi hq.c1lo t33 hq.c2lo t32 hq.c3lo t31
                                · exact oxRec29 E.e360 E.e406 E.e452 E.e498 E.e544 hq t35 t30 t34 hq.c0hi hq.c1lo t33 hq.c2lo t32 hq.c3lo t31
                            · exact oxRec28 E.e359 E.e405 E.e451 E.e497 E.e543 hq t1 t30 t29 hq.c0hi t33 t28 hq.c2lo t32 hq.c3lo t31
                          · exact oxRec27 E.e358 E.e404 E.e450 E.e496 E.e542 hq t1 t30 t29 hq.c0hi hq.c1lo t28 t32 t27 hq.c3lo t31
                        · exact oxRec26 E.e357 E.e403 E.e449 E.e495 E.e541 hq t1 t30 t29 hq.c0hi hq.c1lo t28 hq.c2lo t27 t31 t26
                      · exact oxRec25 E.e356 E.e402 E.e448 E.e494 E.e540 hq t30 t25 t29 hq.c0hi hq.c1lo t28 hq.c2lo t27 hq.c3lo t26
                  · exact oxRec24 E.e355 E.e401 E.e447 E.e493 E.e539 hq t1 t25 t9 hq.c0hi t28 t24 hq.c2lo t27 hq.c3lo t26
                · exact oxRec23 E.e354 E.e400 E.e446 E.e492 E.e538 hq t1 t25 t9 hq.c0hi hq.c1lo t24 t27 t23 hq.c3lo t26
              · exact oxRec22 E.e353 E.e399 E.e445 E.e491 E.e537 hq t1 t25 t9 hq.c0hi hq.c1lo t24 hq.c2lo t23 t26 t22
            · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t36 | t36
              · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t37 | t37
                · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ)) with t38 | t38
                  · rcases le_total c0 ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t39 | t39
                    · rcases le_total y1 ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) with t40 | t40
                      · rcases le_total c3 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t41 | t41
                        · rcases le_total c2 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t42 | t42
                          · rcases le_total c1 (((2 : ℝ) + (((2 : ℝ) + (((2 : ℝ) + ((2 : ℝ) * hminus)) / (2 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t43 | t43
                            · rcases le_total y1 ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t44 | t44
                              · rcases le_total c0 ((((2 : ℝ) * (1.26 : ℝ)) + ((((2 : ℝ) * (1.26 : ℝ)) + ((2 : ℝ) * (1.3254 : ℝ))) / (2 : ℝ))) / (2 : ℝ)) with t45 | t45
                                · exact oxRec21 E.e352 E.e398 E.e444 E.e490 E.e536 hq t25 t44 t9 t45 hq.c1lo t43 hq.c2lo t42 hq.c3lo t41
                                · exact oxRec20 E.e351 E.e397 E.e443 E.e489 E.e535 hq t25 t44 t45 t39 hq.c1lo t43 hq.c2lo t42 hq.c3lo t41
                              · exact oxRec19 E.e349 E.e395 E.e441 E.e487 E.e533 hq t44 t40 t9 t39 hq.c1lo t43 hq.c2lo t42 hq.c3lo t41
                            · exact oxRec18 E.e348 E.e394 E.e440 E.e486 E.e532 hq t25 t40 t9 t39 t43 t38 hq.c2lo t42 hq.c3lo t41
                          · exact oxRec17 E.e347 E.e393 E.e439 E.e485 E.e531 hq t25 t40 t9 t39 hq.c1lo t38 t42 t37 hq.c3lo t41
                        · exact oxRec16 E.e346 E.e392 E.e438 E.e484 E.e530 hq t25 t40 t9 t39 hq.c1lo t38 hq.c2lo t37 t41 t36
                      · exact oxRec15 E.e345 E.e391 E.e437 E.e483 E.e529 hq t40 hq.y1hi t9 t39 hq.c1lo t38 hq.c2lo t37 hq.c3lo t36
                    · exact oxRec14 E.e344 E.e390 E.e436 E.e482 E.e528 hq t25 hq.y1hi t39 hq.c0hi hq.c1lo t38 hq.c2lo t37 hq.c3lo t36
                  · exact oxRec13 E.e343 E.e389 E.e435 E.e481 E.e527 hq t25 hq.y1hi t9 hq.c0hi t38 t24 hq.c2lo t37 hq.c3lo t36
                · exact oxRec12 E.e342 E.e388 E.e434 E.e480 E.e526 hq t25 hq.y1hi t9 hq.c0hi hq.c1lo t24 t37 t23 hq.c3lo t36
              · exact oxRec11 E.e341 E.e387 E.e433 E.e479 E.e525 hq t25 hq.y1hi t9 hq.c0hi hq.c1lo t24 hq.c2lo t23 t36 t22
          · exact oxRec10 E.e340 E.e386 E.e432 E.e478 E.e524 hq t1 hq.y1hi t9 hq.c0hi t24 hq.c1hi hq.c2lo t23 hq.c3lo t22
        · exact oxRec9 E.e383 E.e429 E.e475 E.e521 E.e567 hq t1 hq.y1hi t9 hq.c0hi hq.c1lo hq.c1hi t23 hq.c2hi hq.c3lo t22
      · exact oxRec8 E.e382 E.e428 E.e474 E.e520 E.e566 hq t1 hq.y1hi t9 hq.c0hi hq.c1lo hq.c1hi hq.c2lo hq.c2hi t22 hq.c3hi

/-- **(Q13)** from the entries `OXLZLEZ 6346351218 i n`. -/
theorem claimQ13_of (E : EntriesOX) : ClaimQ13 := by
  intro y1 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 h0 h1 h2 h3 hs s0 s1 hc0 nq q1 q2 q3
  exact q13_cover E (q13hyp_of h0 h1 h2 h3 hs s0 s1 hc0 nq q1 q2 q3)

end Cells

end Kepler
