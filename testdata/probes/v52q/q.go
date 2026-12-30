// q passes r's values along and never asserts.
package v52q

import "probe/v52r"

func Get(l *v52r.Log) any { return v52r.Impl{L: l} }

func GetHidden(l *v52r.Log) any { return v52r.NewHidden(l) }

func GetCfg(l *v52r.Log) any { return v52r.NewCfg(l) }

type Log = v52r.Log
