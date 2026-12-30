// Package raft is a small follower, to show pact on replicated-log code.
package raft

import (
	"errors"
	"sync"
)

type (
	LSN    int
	Term   int
	NodeID int
)

// Entries up to n are on disk. This can't stop being true.
//
//pact:fact Durable(l *Log, n LSN)

// This node may still vote in term t. Granting a vote uses it up.
//
//pact:token affine CanVote(r *Replica, t Term)

// The vote for candidate c in term t is on disk.
//
//pact:fact Voted(r *Replica, t Term, c NodeID)

type Log struct{ entries []string }

//pact:assume provides Durable(l, n) if err == nil
func (l *Log) Sync(n LSN) (err error) { return nil }

func (l *Log) Append(e string) LSN {
	l.entries = append(l.entries, e)
	return LSN(len(l.entries))
}

// state is what the mutex protects.
//
//pact:owned
type state struct {
	term     Term
	votedFor NodeID
	applied  LSN
}

type Replica struct {
	//pact:const
	log *Log

	//pact:guards Own(st)
	mu sync.Mutex
	//pact:const
	st *state
}

func New(l *Log) *Replica {
	st := &state{votedFor: -1}
	st.term = 1
	return &Replica{log: l, st: st}
}

//pact:requires Durable(l, n)
func (r *Replica) ack(to NodeID, l *Log, n LSN) {}

func (r *Replica) HandleAppend(leader NodeID, e string) error {
	n := r.log.Append(e)
	if err := r.log.Sync(n); err != nil {
		return err
	}
	r.ack(leader, r.log, n)
	return nil
}

//pact:requires CanVote(r, t)
//pact:provides Voted(r, t, c) if err == nil
func (r *Replica) persistVote(t Term, c NodeID) (err error) {
	// ... write and fsync the vote ...
	//pact:assume Voted(r, t, c)
	return nil
}

//pact:requires Voted(r, t, c)
func (r *Replica) sendVote(t Term, c NodeID) {}

// startTerm moves to term t. Only a term we have never been in gives a vote.
//
//pact:writes st
//pact:provides CanVote(r, t) if ok
func (r *Replica) startTerm(st *state, t Term) (ok bool) {
	if t <= st.term {
		return false
	}
	st.term = t
	st.votedFor = -1
	//pact:assume CanVote(r, t)
	return true
}

func (r *Replica) HandleVote(t Term, c NodeID) error {
	r.mu.Lock()
	defer r.mu.Unlock()
	if !r.startTerm(r.st, t) {
		return errors.New("stale term")
	}
	if err := r.persistVote(t, c); err != nil {
		return err
	}
	r.st.votedFor = c
	r.sendVote(t, c)
	return nil
}

//pact:reads st
func isStale(st *state, t Term) bool { return t < st.term }

func (r *Replica) Stale(t Term) bool {
	r.mu.Lock()
	defer r.mu.Unlock()
	return isStale(r.st, t)
}
