use caylex_core::{
    Error, ResourceContext, ResourceLimits, ResourceScope,
    resources::{FaultInjection, budget_active, checkpoint},
};

fn is_injected(result: caylex_core::Result<()>) -> bool {
    matches!(
        result,
        Err(Error::TimeLimit {
            elapsed_ms: 0,
            limit_ms: 0
        })
    )
}

#[test]
fn the_nth_checkpoint_and_all_later_ones_fail() {
    assert!(!budget_active());
    for n in 1..=5u64 {
        let fault = FaultInjection::fail_at(n);
        assert!(budget_active());
        for i in 1..=8u64 {
            let result = checkpoint();
            assert_eq!(is_injected(result), i >= n, "n = {n}, i = {i}");
            assert_eq!(fault.fired(), i >= n);
        }
        assert_eq!(fault.checkpoints(), 8);
        drop(fault);
        assert!(!budget_active());
        assert!(checkpoint().is_ok());
    }
}

#[test]
fn counting_never_fails_and_counts_every_checkpoint() {
    let counter = FaultInjection::counting();
    for _ in 0..1000 {
        checkpoint().unwrap();
    }
    assert_eq!(counter.checkpoints(), 1000);
    assert!(!counter.fired());
}

#[test]
#[should_panic(expected = "1-based")]
fn index_zero_is_rejected() {
    let _ = FaultInjection::fail_at(0);
}

#[test]
fn guards_nest_and_may_drop_in_any_order() {
    let outer = FaultInjection::fail_at(4);
    checkpoint().unwrap();
    let inner = FaultInjection::fail_at(2);
    checkpoint().unwrap();
    // Inner sees its 2nd checkpoint (outer its 3rd).
    assert!(is_injected(checkpoint()));
    assert!(inner.fired() && !outer.fired());
    assert_eq!((outer.checkpoints(), inner.checkpoints()), (3, 2));
    // Dropping the outer guard first leaves the inner one armed.
    drop(outer);
    assert!(budget_active());
    assert!(is_injected(checkpoint()));
    assert_eq!(inner.checkpoints(), 3);
    drop(inner);
    assert!(!budget_active());
    checkpoint().unwrap();
    // A fresh guard starts counting from one again.
    let fresh = FaultInjection::fail_at(1);
    assert!(is_injected(checkpoint()));
    assert_eq!(fresh.checkpoints(), 1);
}

#[test]
fn faults_compose_with_resource_scopes() {
    let fault = FaultInjection::fail_at(3);
    {
        // Entering a scope checks once (1); an unlimited scope does too (2).
        let _scope = ResourceScope::enter(ResourceLimits {
            time_limit_ms: Some(60_000),
            memory_limit_bytes: None,
        })
        .unwrap();
        let _unlimited = ResourceScope::enter(ResourceLimits::default()).unwrap();
        assert_eq!(fault.checkpoints(), 2);
        assert!(is_injected(checkpoint()));
    }
    // Scopes left; the fault still holds the budget active and stays sticky.
    assert!(budget_active());
    assert!(is_injected(checkpoint()));
    drop(fault);
    assert!(!budget_active());

    // A real expired deadline still reports its own limit under a counter.
    let counter = FaultInjection::counting();
    let scope = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(0),
        memory_limit_bytes: None,
    });
    assert!(matches!(scope, Err(Error::TimeLimit { limit_ms: 0, .. })));
    assert_eq!(counter.checkpoints(), 1);
    drop(counter);
    assert!(!budget_active());
}

#[test]
fn faults_stay_on_their_thread_and_out_of_snapshots() {
    let fault = FaultInjection::fail_at(1);
    let context = ResourceContext::capture();
    std::thread::spawn(move || {
        assert!(!budget_active());
        let _inherited = context.enter().unwrap();
        assert!(!budget_active());
        checkpoint().unwrap();
    })
    .join()
    .unwrap();
    assert_eq!(fault.checkpoints(), 0);
    assert!(is_injected(checkpoint()));
}
